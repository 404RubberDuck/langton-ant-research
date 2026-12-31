"""Check the triple spiral with Python 3.10+ and the standard library."""
import argparse
import re
from collections import defaultdict
from pathlib import Path
from typing import NamedTuple

if not __debug__:
    raise RuntimeError("Run with assertions enabled. Remove -O or -OO.")

HERE = Path(__file__).resolve().parent
CENTER = (-300, -239)
V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
FACING = dict(N=(0, 1), E=(1, 0), S=(0, -1), W=(-1, 0))
LENGTHS = (24910, 21272, 22538)


class Row(NamedTuple):
    """From pose p, follow word to q, then repeat V. Translate by d per group."""
    p: tuple
    d: tuple
    q: tuple
    m: int
    growth: int
    word: str

    def turns(self, n):
        return self.word + V * (self.m + n * self.growth)


def load():
    lines = (HERE.parent / "board.txt").read_text(encoding="ascii").splitlines()
    board = {tuple(map(int, line.split())) for line in lines}
    assert len(board) == len(lines) == 25568 and all(len(p) == 2 for p in board)
    rows = []
    for line in (HERE / "words.txt").read_text(encoding="ascii").splitlines():
        x, y, h, a, b, u, v, k, m, growth, word = line.split()
        assert set(word) <= set("RL") and h in FACING and k in FACING
        rows.append(Row((int(x), int(y), h), (int(a), int(b)),
                        (int(u), int(v), k), int(m), int(growth), word))
    assert len(rows) == 15 and rows[0].p == (0, 0, "N")
    return rows, board


def move(pose, shift, n=1):
    x, y, h = pose
    return x + n*shift[0], y + n*shift[1], h


def draw(pose, turns, quarter=None, visits=None):
    """Trace a proposed sequence, without reading the board."""
    x, y, h = pose
    heading = "NESW".index(h)
    for turn in turns:
        if quarter:
            for z, mid, sign in zip((x, y), CENTER, quarter):
                assert z >= mid + 3 if sign > 0 else z <= mid - 4
        if visits is not None:
            visits[x, y].append(turn)
        heading = (heading + (1 if turn == "R" else -1)) % 4
        dx, dy = FACING["NESW"[heading]]
        x, y = x + dx, y + dy
    return x, y, "NESW"[heading]


def geometry(rows):
    """The four growing sides and the fixed connector must fit end to end."""
    shifts = [(2, 2), (-2, 2), (-2, -2), (2, -2), (2, 2)]
    assert len(V) == 32 and V.count("L") == V.count("R")
    for j, row in enumerate(rows):
        after = rows[(j + 1) % 15]
        target = move(after.p, after.d, int(j == 14))
        assert row.d == shifts[j % 5] and row.growth == int(j % 5 < 4)
        assert row.m >= 1 and draw(row.p, row.word, row.d) == row.q
        if row.growth:
            delta = tuple(b - a for a, b in zip(row.d, after.d))
            assert draw(row.q, V, row.d) == move(row.q, delta)
            last = move(row.q, delta, row.m - 1)
            assert draw(last, V, after.d) == move(row.q, delta, row.m) == target
        else:
            assert row.d == after.d and draw(row.q, V * row.m, row.d) == target
    # In each crossing two laps reach one square from the north,
    # then leave it in opposite directions. The entire bend shifts by (2,2).
    for j, k, x, y, turn in [(0, 146, -13, 9, "L"), (5, 160, -13, 9, "R"),
                             (5, 1504, -167, 25, "L"), (10, 1504, -167, 25, "R")]:
        row = rows[j]
        assert draw(row.p, row.word[:k]) == (x, y, "S") and row.word[k] == turn
    for j, length in enumerate(LENGTHS):
        lap = "".join(row.turns(0) for row in rows[5*j:5*j+5])
        assert len(lap) == length
        assert lap.count("R") - lap.count("L") == (248, 324, 212)[j]


def partner(z):
    """The corresponding cell one group earlier."""
    return tuple(x + 2 if x < mid else x - 2 for x, mid in zip(z, CENTER))


def expand(cells):
    return {(u, v) for x, y in cells for u in (x-2, x+2) for v in (y-2, y+2)
            if partner((u, v)) == (x, y)}


def histories(rows, n):
    visits = defaultdict(list)
    for row in rows:
        draw(move(row.p, row.d, n), row.turns(n), visits=visits)
    return dict(visits)


def replay(rows, board, triples, snapshots=False):
    """Only the board controls the motion. Compare every turn afterwards."""
    black = board.copy()
    x = y = steps = radius = winding = 0
    dx, dy = 0, 1
    boundaries = [board]
    for n in range(triples):
        assert steps == 192*n*n + 68528*n
        for j, row in enumerate(rows):
            assert (x, y) == move(row.p, row.d, n)[:2]
            assert (dx, dy) == FACING[row.p[2]]
            for expected in row.turns(n):
                site = x, y
                if site in black:
                    dx, dy = -dy, dx
                    black.remove(site)
                    observed = "L"
                else:
                    dx, dy = dy, -dx
                    black.add(site)
                    observed = "R"
                assert observed == expected, (steps, site, expected, observed)
                # Westward ray from the face center (-299.5, -238.5).
                if x <= CENTER[0] and min(y, y + dy) == CENTER[1]:
                    winding -= dy
                x, y = x + dx, y + dy
                steps += 1
                radius = max(radius, abs(x), abs(y))
            if snapshots and n == 0:
                boundaries.append(black.copy())
            if j % 5 == 4:
                assert winding == 3*n + j//5 + 1
                assert len(black) == 25568 + 784*n + (248, 572, 784)[j//5]
        assert (x, y, dx, dy) == (2*n+2, 2*n+2, 0, 1)
    if snapshots:
        return boundaries
    print(f"{3*triples:,} laps, {steps:,} steps, position {(x, y)} north, "
          f"{len(black):,} black squares, maximum radius {radius:,}.")


def finite(rows, board):
    """Compute the base case and the sites protected from future visits."""
    geometry(rows)
    first = histories(rows, 0)
    second = histories(rows, 1)
    assert second.keys() == expand(first)
    assert all(first[partner(z)] == turns for z, turns in second.items())

    # Recover all the required first left turns, including those on later laps.
    new = {z for z, turns in first.items() if turns[0] == "L"}
    required = new.copy()
    for n in range(1, 51):
        new = expand(new).difference(first, required)
        required.update(new)
        if not new:
            break
    assert n == 50 and not new and required == board

    boards = replay(rows, board, 1, snapshots=True)
    assert boards[-1] == board ^ {z for z, turns in first.items() if len(turns) % 2}
    difference = boards[-1] ^ expand(board)
    protected = set()
    for z in difference:
        z = partner(z)
        while z not in protected:
            protected.add(z)
            z = partner(z)
    assert (len(first), len(difference), len(protected)) == (35003, 688, 75630)
    assert all(partner(z) in protected for z in protected | difference)
    assert protected.isdisjoint(first)
    return boards, protected


def decode(blocks):
    """Bit i + 864*j encodes physical square (i-732, j-599)."""
    # Read the blocks independently as 864 little-endian bytes per eight rows.
    words = [int(x, 16) for x in blocks.strip().split(",")]
    assert len(words) == 90 and all(0 <= x < 1 << 6912 for x in words)
    raw = b"".join(x.to_bytes(864, "little") for x in reversed(words))
    mask = int.from_bytes(raw, "little")
    return {(i % 864 - 732, i // 864 - 599)
            for i, bit in enumerate(reversed(bin(mask)[2:])) if bit == "1"}


def check_lean(rows, boards, protected):
    lean = HERE.parent / "lean"
    masks = (lean / "TriMasks.lean").read_text(encoding="utf-8")
    fields = re.findall(r"^def (board\d+|excluded) : Nat := pack \[([\s0-9a-fx,]+)\]$",
                        masks, re.MULTILINE)
    expected = {f"board{j}": b for j, b in enumerate(boards)}
    expected["excluded"] = protected
    assert len(fields) == len(expected) == 17
    assert {name: decode(value) for name, value in fields} == expected

    table = (lean / "TriTable.lean").read_text(encoding="utf-8")
    assert CENTER == (-308 + 8, -199 - 40)
    assert "def center : Cell := (-308,-199)" in table
    assert f'def lane : Word := letters "{V}"' in table
    data = [s for s in table.splitlines() if re.match(r"^def r\d+ :", s)]
    assert len(data) == len(rows)
    for j, (line, row) in enumerate(zip(data, rows)):
        fields = re.findall(r"\b(?:sw|nw|se|ne)\b|[RL]+(?=\")|-?\d+", line)
        assert j == int(fields.pop(0))
        if row.growth:
            q = fields.pop(0)
            assert row.d == (2 if q[1] == "e" else -2, 2 if q[0] == "n" else -2)
            assert ': Row :=' in line and '", lane,' in line
        else:
            assert row.d == (2, 2) and ': Cap :=' in line and '++ copies lane' in line
        x, y, a, b = map(int, fields[:4])
        assert (x - 300, y - 239) == row.p[:2] and (a, b) == FACING[row.p[2]]
        assert fields[4:] == [row.word, str(row.m)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--triples", type=int, default=0,
                        help="also simulate this many groups of three laps from the start")
    args = parser.parse_args()
    if args.triples < 0:
        parser.error("--triples must be nonnegative")
    rows, board = load()
    boards, protected = finite(rows, board)
    check_lean(rows, boards, protected)
    print("All 25,568 starting squares agree across the board, turn sequences and Lean.")
    print("All 15 rows and 17 masks match. The first three laps miss all 75,630 protected sites.")
    if args.triples:
        replay(rows, board, args.triples)
