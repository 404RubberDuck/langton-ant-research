"""Compare the four-lap starting board, turn sequences and Lean data.

The optional replay starts with board.txt and uses just Langton's rule.
Every turn is checked against the one predicted by words.txt.
"""

import argparse
from collections import namedtuple
from itertools import combinations
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run without -O so that all checks are enabled.")

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
CENTER = (585, -3296)  # cell northeast of the point the laps surround
HEAD = "NESW"
DX = (0, 1, 0, -1)
DY = (1, 0, -1, 0)
V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
# The row starts at (x,y) with heading d. It shifts by (a,b) in each
# successive group. The fixed part w ends at (u,v) with heading e in
# group zero. This is followed by m+k copies of V in group k.
Row = namedtuple("Row", "x y d a b u v e m w")


def rows():
    table = []
    for line in (HERE / "words.txt").read_text(encoding="ascii").splitlines():
        x, y, d, a, b, u, v, e, m, extra, w = line.split()
        assert extra == "1" and w and set(w) <= set("LR")
        table.append(Row(int(x), int(y), HEAD.index(d), int(a), int(b),
                         int(u), int(v), HEAD.index(e), int(m), w))
    assert len(table) == 16 and min(r.m for r in table) >= 2
    assert sum(len(r.w) + 32*r.m for r in table) == 485168
    return table


def load_board():
    cells = set()
    for line in (HERE.parent / "board.txt").read_text(encoding="ascii").splitlines():
        x, y = map(int, line.split())
        assert (x, y) not in cells, ("duplicate", x, y)
        cells.add((x, y))
    assert len(cells) == 208649
    return cells


def pull(z):
    """Which square in the previous group supplies this turn list?"""
    x, y = z
    a, b = CENTER
    return x+2 if x < a else x-2, y+2 if y < b else y-2


def preimage(squares):
    """All squares whose partners are in squares, including split copies."""
    a, b = CENTER
    for x, y in squares:
        if x < a+2:
            if y < b+2:
                yield x-2, y-2
            if y >= b-2:
                yield x-2, y+2
        if x >= a-2:
            if y < b+2:
                yield x+2, y-2
            if y >= b-2:
                yield x+2, y+2


def visits(table, k):
    """Follow the proposed turns without consulting any board colors."""
    x, y, d = -2*k, 2*k, 0
    turns = {}
    for i, r in enumerate(table):
        assert (x, y, d) == (r.x+k*r.a, r.y+k*r.b, r.d)
        assert (r.a, r.b) == [(-2, 2), (-2, -2), (2, -2), (2, 2)][i % 4]
        assert d == -i % 4 and r.e == (-i-1) % 4
        s = table[(i+1) % len(table)]
        word = r.w + V*(r.m+k)
        for j, ch in enumerate(word):
            if j == len(r.w):
                assert (x, y, d) == (r.u+k*r.a, r.v+k*r.b, r.e)
            if j == len(r.w)+32:
                assert (x, y, d) == (r.u+k*r.a+s.a-r.a, r.v+k*r.b+s.b-r.b, r.e)
            if j < len(r.w)+32:
                assert (x-CENTER[0])*r.a >= 8 and (y-CENTER[1])*r.b >= 8
            if j >= len(word)-32:
                assert (x-CENTER[0])*s.a >= 8 and (y-CENTER[1])*s.b >= 8
            earlier = turns.get((x, y), "")
            assert not earlier or earlier[-1] != ch
            turns[x, y] = earlier + ch
            d = (d + (1 if ch == "R" else -1)) % 4
            x += DX[d]
            y += DY[d]
    assert (x, y, d) == (-2*(k+1), 2*(k+1), 0)
    return turns


def certificate(table, board):
    """Recover the initial black cells, the first update and the excluded set."""
    first = visits(table, 0)
    second = visits(table, 1)
    assert second.keys() == set(preimage(first))
    assert all(first[pull(z)] == word for z, word in second.items())
    del second

    # A first left turn needs a black cell. Include later requirements
    # only where the current group leaves a cell untouched.
    new = {z for z, word in first.items() if word[0] == "L"}
    required = new.copy()
    for depth in range(1, 262):
        new = set(preimage(new)).difference(first, required)
        if not new:
            break
        required.update(new)
    assert not new and depth == 261 and required == board
    assert all((z in board) == (word[0] == "L") for z, word in first.items())
    end = board ^ {z for z, word in first.items() if len(word) % 2}
    diff = set(preimage(board)) ^ end

    # Each discrepancy has a partner in a closed set missed by group zero.
    excluded = set()
    for z in diff:
        z = pull(z)
        while z not in excluded:
            excluded.add(z)
            z = pull(z)
    assert excluded.isdisjoint(first)
    assert all(pull(z) in excluded for z in diff)
    assert all(pull(z) in excluded for z in excluded)
    assert (len(first), len(end), len(diff), len(excluded)) == (246469, 212829, 4052, 546381)
    return end, excluded


def masks():
    """Read the Lean masks directly. Each expression is a literal, a name,
    or a pair of earlier bit strings joined by a shift and a bitwise OR.
    """
    parts = {"0": 0}
    for i in range(5):
        with (LEAN / f"QLGrid{i}.lean").open(encoding="utf-8") as module:
            for line in module:
                if not line.startswith("def "):
                    continue
                key, value = line[4:].strip().split(" : Nat := ")
                assert key not in parts
                if value.startswith("0x"):
                    parts[key] = int(value, 16)
                elif value.startswith("("):
                    m = re.fullmatch(r"\((bx\d+) <<< (\d+)\) \|\|\| (0|bx\d+)", value)
                    assert m
                    top, shift, bottom = m.groups()
                    assert parts[bottom].bit_length() <= int(shift) < 2176*7040
                    parts[key] = (parts[top] << int(shift)) | parts[bottom]
                else:
                    parts[key] = parts[value]
                if not key.startswith("bx"):
                    yield key, parts[key].to_bytes(2176*7040//8, "little")


def packed(board):
    """Physical square (x,y) is bit 2176*(y+6816) + (x+503)."""
    data = bytearray(2176*7040//8)
    for x, y in board:
        assert 0 <= x+503 < 2176 and 0 <= y+6816 < 7040
        i = 2176*(y+6816) + (x+503)
        data[i//8] |= 1 << (i % 8)
    return data


def check_lean(table, board, end, excluded):
    text = (LEAN / "QLWords.lean").read_text(encoding="utf-8")
    assert f'def lane : Word := letters "{V}"' in text
    data = [s for s in text.splitlines() if re.match(r"^def r\d+ :", s)]
    assert len(data) == len(table)
    for i, (line, row) in enumerate(zip(data, table)):
        parts = re.findall(r'\b(?:sw|nw|se|ne)\b|[RL]+(?=")|-?\d+', line)
        assert parts[:2] == [str(i), ("nw", "sw", "se", "ne")[i % 4]]
        x, y, a, b = map(int, parts[2:6])
        assert (x+585, y-3296, a, b) == (row.x, row.y, DX[row.d], DY[row.d])
        assert parts[6:] == [row.w, str(row.m)]
    assert "def center : Cell := (577,-3256)" in (LEAN / "FourRun.lean").read_text(encoding="utf-8")
    assert CENTER == (577+8, -3256-40)
    stream = masks()
    assert next(stream) == ("holes", packed(excluded))
    black = board.copy()
    assert next(stream) == ("g0", packed(black))
    for j, r in enumerate(table, 1):
        x, y, d = r.x, r.y, r.d
        for expected in r.w + V*r.m:
            square = x, y
            turn = "L" if square in black else "R"
            assert expected == turn
            black.symmetric_difference_update([square])
            d = (d + (1 if turn == "R" else -1)) % 4
            x += DX[d]
            y += DY[d]
        assert next(stream) == (f"g{j}", packed(black))
    assert next(stream, None) is None and black == end


# One meeting for each pair in group zero. The offsets are measured
# from the start of the respective rows, as in Quad.shared_squares in FourLaw.lean.
MEETINGS = [
    (0, 17824, 4, 18310, -20, -2194, "N"),
    (2, 7168, 10, 7490, 755, -5465, "S"),
    (2, 1650, 14, 2118, 736, -6142, "S"),
    (4, 2333, 8, 1797, 418, -651, "E"),
    (6, 20052, 14, 20170, 1204, -4364, "S"),
    (8, 10500, 12, 11794, 403, -1727, "N"),
]


def replay(table, board, groups):
    """The words predict the turns. Only the color determines each move."""
    black = board.copy()
    x = y = d = steps = 0
    first_laps = [set() for _ in range(4)]
    for k in range(groups):
        west = east = x
        south = north = y
        for i, row in enumerate(table):
            assert (x, y, d) == (row.x+k*row.a, row.y+k*row.b, row.d)
            if i % 4 == 0:
                lap_start = steps
                winding = 0
            checks = {}
            for a, u, b, v, px, py, direction in MEETINGS:
                if i in (a, b):
                    checks[u if i == a else v] = (px+k*row.a, py+k*row.b,
                                                   direction, "L" if i == a else "R")
            for j, expected in enumerate(row.w + V*(row.m+k)):
                square = x, y
                if k == 0:
                    first_laps[i//4].add(square)
                if square in black:
                    turn = "L"
                    black.remove(square)
                    delta = -1
                else:
                    turn = "R"
                    black.add(square)
                    delta = 1
                assert turn == expected, (steps, x, y, turn, expected)
                if j in checks:
                    assert checks.pop(j) == (x, y, HEAD[d], turn)
                d = (d + delta) % 4
                # Count signed crossings of the westward ray from (584.5,-3296.5).
                if x < 585:
                    if y == -3296 and d == 2:
                        winding += 1
                    if y == -3297 and d == 0:
                        winding -= 1
                assert 0 <= winding <= 1
                x += DX[d]
                y += DY[d]
                steps += 1
                if x < west:
                    west = x
                if x > east:
                    east = x
                if y < south:
                    south = y
                if y > north:
                    north = y
            assert not checks
            if i % 4 == 3:
                assert winding == 1
                assert steps - lap_start == (113422, 129364, 112698, 129684)[i//4] + 128*k
        assert (west, east, south, north) == (-475-2*k, 1659+2*k, -6780-2*k, 8+2*k)
        n = k + 1
        assert (steps, x, y, d) == (256*n*n+484912*n, -2*n, 2*n, 0)
        assert len(black) == 208649+4180*n
    # Pre-turn sites shared by two laps of the first group. If three laps
    # shared a square, it would occur in three of the pairwise intersections.
    overlaps = [a & b for a, b in combinations(first_laps, 2)]
    assert [len(s) for s in overlaps] == [230, 219, 55, 18, 225, 256]
    shared = set.union(*overlaps)
    assert len(shared) == sum(map(len, overlaps)) == 1003
    print("First four laps: 1,003 squares visited by two different laps, none by three.")
    print(f"{4*groups:,} laps, {steps:,} steps, position ({x}, {y}) north, "
          f"{len(black):,} black squares, maximum radius {-south:,}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--groups", type=int, default=1,
                        help="groups of four laps to replay from the beginning (default 1)")
    args = parser.parse_args()
    if args.groups < 1:
        parser.error("use at least one group")
    table, board = rows(), load_board()
    end, excluded = certificate(table, board)
    check_lean(table, board, end, excluded)
    print("All 208,649 starting squares agree across the board, turn sequences and Lean.")
    print("All 16 rows and 18 masks match. The first four laps miss all 546,381 excluded sites.")
    replay(table, board, args.groups)
