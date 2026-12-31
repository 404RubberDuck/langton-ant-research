"""Reconstruct all 22 generated Lean sources in memory and compare every byte.

No files are written. The input is the starting board and the 16 rows of
words.txt. The proof checks the resulting data in Lean's kernel.
"""
from contextlib import contextmanager
from io import StringIO

import fourcheck as f


@contextmanager
def module(name, deps):
    out = StringIO()
    for d in deps:
        print('import', d, file=out)
    print('namespace Quad\nopen Ant Corner Twin Corner.Quarter\nset_option maxRecDepth 150000\nset_option maxHeartbeats 40000000', file=out)
    yield out
    path = f.LEAN / (name + '.lean')
    assert out.getvalue().encode('utf-8') == path.read_bytes(), path.name + " does not match"


def pose(x, y, d):
    return f'(({x-f.CENTER[0]},{y-f.CENTER[1]}),{[(0,1),(1,0),(0,-1),(-1,0)][d]})'


def idx(x, y):
    x = x-f.CENTER[0]+1088
    y = y-f.CENTER[1]+3520
    assert 0 <= x < 2176 and 0 <= y < 7040
    return y*2176+x


def bits(points):
    data = bytearray(2176*7040//8)
    for p in points:
        i = idx(*p)
        data[i//8] |= 1 << (i%8)
    return data


class Deck:
    """Express boards as trees of shared fragments up to 4096 bytes."""
    def __init__(self, prefix="bx"):
        self.prefix = prefix
        self.reg = {}

    def node(self, data):
        if data in self.reg:
            return self.reg[data]
        if not any(data):
            return '0'
        if len(data) <= 4096:
            expr = hex(int.from_bytes(data, 'little'))
        else:
            m = len(data)//2
            a = self.node(data[:m])
            b = self.node(data[m:])
            if b == '0':
                return a
            expr = f'({b} <<< {m*8}) ||| {a}'
        key = self.prefix + str(len(self.reg))
        self.reg[data] = key
        print(f'def {key} : Nat := {expr}', file=self.out)
        return key

    def define(self, name, data):
        var = self.node(bytes(data))
        print(f'def {name} : Nat := {var}', file=self.out)


def stamp(row, data):
    x, y, d = row.x, row.y, row.d
    for c in row.w + f.V * row.m:
        k = idx(x, y)
        assert (data[k//8] >> (k%8) & 1) == (c == 'L')
        data[k//8] ^= 1 << (k%8)
        d = (d+(1 if c == 'R' else -1))%4
        x += (0, 1, 0, -1)[d]
        y += (1, 0, -1, 0)[d]


def grids(rows):
    """Encode the excluded set and the board at each of the 17 row boundaries."""
    black = f.load_board()
    after, holes = f.certificate(rows, black)
    current = bits(black)
    b = Deck()
    with module('QLGrid0', ['Slicer', 'Border']) as out:
        b.out = out
        b.define('holes', bits(holes))
        b.define('g0', current)
        print('end Quad', file=out)
    for i in range(1, 5):
        with module(f'QLGrid{i}', [f'QLGrid{i-1}']) as out:
            b.out = out
            for j in range(4*i-4, 4*i):
                stamp(rows[j], current)
                b.define(f'g{j+1}', current)
            print('end Quad', file=out)
    assert current == bits(after)


def words(rows):
    with module('QLWords', ['Rows', 'Mathlib.Tactic.Ring']) as out:
        print("""def letters (s : String) : Word := s.toList.map (fun c => c == 'L')""", file=out)
        print(f'def lane : Word := letters "{f.V}"', file=out)
        for j, r in enumerate(rows):
            q = ['nw', 'sw', 'se', 'ne'][j%4]
            print(f'def r{j} : Row := ⟨{q}, {pose(r.x,r.y,r.d)}, letters "{r.w}", lane, {r.m}⟩', file=out)
        print(f'def exitZero : Pose := {pose(-2,2,0)}', file=out)
        print("""/-- One side repeat is 32 ant steps. -/
theorem laneSize : lane.length = 32 := by decide +kernel
#print axioms laneSize
end Quad""", file=out)


def check_rows(rows):
    link = """  have link : (fun n => moved nw n exitZero) = (fun n => r0.entry (n+1)) := by
    funext n
    change moved nw n (slide (shift nw) r0.p) = moved nw (n+1) r0.p
    rw [moved_succ, moved, slide_order]
    rfl
  rw [← link]
"""
    for j, r in enumerate(rows):
        k = j+1
        l = len(r.w) + 32*r.m
        p = f'r{k}.p' if k < 16 else 'exitZero'
        ex = f'r{k}.entry' if k < 16 else '(fun n => r0.entry (n+1))'
        # Chain the row imports so the large kernel checks run one at a time.
        deps = ['QLWords', 'Segments'] if j == 0 else [f'QLRow{j-1}']
        with module(f'QLRow{j}', deps + [f'QLGrid{1+j//4}']) as out:
            print(f"""/-- The quadrant, length and endpoint checks for row {j}. -/
theorem fit{j} : r{j}.Fits {p} {l} := Row.checked (by decide +kernel)

/-- For each k, row {j} has the stated endpoints, the history
identity at all sites, and exactly {l} + 32k updates. -/
theorem section{j} : Section r{j}.entry {ex} r{j}.word {l} 32 := by
{link if k == 16 else ''}  rw [← laneSize]
  exact fit{j}.sectionOf

#print axioms fit{j}
#print axioms section{j}""", file=out)
            subdivide(out, j, r)
            print('end Quad', file=out)


def subdivide(out, j, row, cap=6600):
    """Check at most 6,600 turns per proof. Each cut works on a band
    of consecutive bits that contains the next 220 squares read.
    """
    deck = Deck(f"z{j}a")
    deck.out = out
    word = row.w + f.V*row.m
    x, y, d = row.x, row.y, row.d
    old = f'g{j}'
    start = f'r{j}.p'
    names = []
    for r, off in enumerate(range(0, len(word), cap)):
        delta = bytearray(2176*7040//8)
        cuts, visits = [], []
        part = word[off:off+cap]
        last = off+len(part) == len(word)
        for i, c in enumerate(part):
            k = idx(x, y)
            visits.append(k)
            delta[k//8] ^= 1 << (k%8)
            d = (d+(1 if c == 'R' else -1))%4
            x += (0, 1, 0, -1)[d]
            y += (1, 0, -1, 0)[d]
            if len(visits) == 220 or i+1 == len(part):
                cuts.append((min(visits), max(visits)-min(visits)+1, len(visits)))
                visits = []
        mark = f'{j}u{r}'
        finish = pose(x,y,d)
        if last:
            new = f'g{j+1}'
        else:
            new = 'm'+mark
            ds = deck.node(bytes(delta))
            print(f'def {new} : Nat := {old} ^^^ {ds}', file=out)
        cs = '['+', '.join('⟨%s,%s,%s⟩'%z for z in cuts)+']'
        wanted = f'((r{j}.word 0).drop {off})'
        if not last:
            wanted = f'({wanted}.take {len(part)})'
        print(f"""def cut{mark} : List Cut := {cs}
/-- Exact ant execution of row {j}, offsets {off} through {off+len(part)-1}. -/
theorem piece{mark} : Piece holes {start} {old} {finish} {new} {wanted} :=
  inspectedTo (is := cut{mark}) (by decide +kernel)
#print axioms piece{mark}""", file=out)
        old, start = new, finish
        names.append('piece'+mark)
    expr = names.pop()+'.checked'
    while names:
        expr = f'({names.pop()}.splice {expr})'
    print(f"""/-- Row {j} at k = 0 is legal from g{j}, ends with g{j+1} and misses H. -/
theorem legal{j} : Verified holes r{j}.p g{j} g{j+1} (r{j}.word 0) := by
  simpa only [List.drop_zero] using {expr}
#print axioms legal{j}""", file=out)


if __name__ == '__main__':
    rows = f.rows()
    grids(rows)
    words(rows)
    check_rows(rows)
    print("All 22 generated Lean files agree byte for byte.")
