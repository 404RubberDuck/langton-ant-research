"""Check the starting board, the geometry and the simulation. Standard library only. Run with Python 3.10+."""
import argparse
import re
from pathlib import Path

if not __debug__:
    raise RuntimeError("The checks require Python assertions. Remove -O or -OO.")

here = Path(__file__).resolve().parent
words = dict(line.split() for line in (here / "words.txt").read_text().splitlines())
V, O, F, T, J, K = (words[key] for key in "VOFTJK")
assert all(set(w) == {"L", "R"} for w in words.values())
assert [len(w) for w in (V, O, F, T, J, K)] == [32, 481, 367, 98, 113, 227]

inner = F + T * 13
corners = [O + V * 33 + J + F + T * 9, inner, inner, inner,
           F + T * 10 + K + V * 2 + O, O, O, O]
counts = [32, 38, 55, 22, 64, 80, 97, 64]
origins = [(0, 0), (-104, -373), (194, -422), (243, -56),
           (9, -7), (-113, -384), (205, -431), (252, -45), (-2, 2)]
directions = [(0, 1), (-1, 0), (0, -1), (1, 0)]
shifts = [(-2, 2), (-2, -2), (2, -2), (2, 2)]
center = (72, -260)


def add(p, v, k=1):
    return p[0] + k * v[0], p[1] + k * v[1]


def partner(z):
    """Look up the corresponding square one pair earlier."""
    x, y = z
    return (x + 2 if x < center[0] else x - 2,
            y + 2 if y < center[1] else y - 2)


def trace(position, heading, letters):
    """Follow given turns without using the board. End with one empty letter."""
    for letter in letters:
        yield position, heading, letter
        a, b = heading
        heading = (b, -a) if letter == "R" else (-b, a)
        position = add(position, heading)
    yield position, heading, ""


def pair(n):
    return "".join(c + V * (m + n) for c, m in zip(corners, counts))


def safely_inside(p, shift):
    # A cut at b separates coordinates b-1 and b.
    return all(u >= b + 3 if sign > 0 else u <= b - 4
               for u, b, sign in zip(p, center, shift))


def geometry():
    """Check every fixed part and both ends of every straight run."""
    for i, (corner, m) in enumerate(zip(corners, counts)):
        d, e = shifts[i % 4], shifts[(i + 1) % 4]
        incoming, outgoing = directions[i % 4], directions[(i + 1) % 4]
        bend = list(trace(origins[i], incoming, corner))
        h, direction, _ = bend[-1]
        assert direction == outgoing
        connector = list(trace(h, direction, V))
        displacement = (e[0] - d[0], e[1] - d[1])
        assert connector[-1] == (add(h, displacement), outgoing, "")
        assert add(h, displacement, m) == origins[i + 1]
        assert all(safely_inside(p, d) for p, _, _ in bend + connector)
        assert all(safely_inside(add(p, displacement, m - 1), e)
                   for p, _, _ in connector)
    assert sum(len(c) + 32 * m for c, m in zip(corners[:4], counts[:4])) == 12526
    assert len(pair(0)) == 25848
    assert sum(c.count("R") - c.count("L") for c in corners) == 828
    assert V.count("R") == V.count("L")


def load_board():
    rows = (here.parent / "board.txt").read_text().splitlines()
    board = {tuple(map(int, row.split())) for row in rows}
    assert len(rows) == len(board) == 8318
    assert all(len(p) == 2 for p in board)
    return board


def enlarged(board):
    return {z for x, y in board for i in (-2, 2) for j in (-2, 2)
            for z in [(x + i, y + j)] if partner(z) == (x, y)}


def base():
    """The one computation used for the induction."""
    start = load_board()
    current = start.copy()
    read = set()
    for p, v, letter in trace((0, 0), (0, 1), pair(0)):
        if letter:
            assert (p in current) == (letter == "L")
            current.symmetric_difference_update({p})
            read.add(p)
    assert (p, v) == ((-2, 2), (0, 1))
    assert max(max(abs(x), abs(y)) for x, y in read) == 446

    expected = enlarged(start)
    extra = current ^ expected
    assert extra == current - expected
    # Close all partners of the discrepancies under further applications.
    protected = set()
    frontier = extra
    while frontier:
        frontier = {partner(z) for z in frontier} - protected
        protected.update(frontier)
    assert protected.isdisjoint(read)
    assert all(partner(p) in protected for p in protected | extra)
    sizes = [len(s) for s in (start, current, expected, extra, read, protected)]
    assert sizes == [8318, 9146, 8382, 764, 13792, 38517]
    return start, current, read, protected


def reconstruct():
    """An independent compact specification of the input from the first 17 pairs."""
    first = {}
    p, v = (0, 0), (0, 1)
    for n in range(17):
        for p, v, letter in trace(p, v, pair(n)):
            if letter:
                first.setdefault(p, letter)
    return {p for p, letter in first.items() if letter == "L"}


def check_mask(board):
    """Decode the actual integer used by the Lean proof."""
    source = (here.parent / "lean" / "Masks.lean").read_text(encoding="utf-8")
    (literal,) = re.findall(r"^def initialBits : Nat := (0x[0-9a-fA-F]+)$",
                            source, re.MULTILINE)
    bits = int(literal, 16)
    assert bits.bit_length() <= 400 * 464
    cells = {(i % 400 - 128, i // 400 - 446)
             for i, b in enumerate(reversed(bin(bits)[2:])) if b == "1"}
    assert cells == board


def simulate(board, how_many):
    """Only the color determines the turn. Check the prediction after each move."""
    black = board.copy()
    p, dx, dy = (0, 0), 0, 1
    elapsed = radius = 0
    for n in range(how_many):
        for j, expected in enumerate(pair(n), start=1):
            if p in black:
                black.remove(p)
                dx, dy = -dy, dx
                actual = "L"
            else:
                black.add(p)
                dx, dy = dy, -dx
                actual = "R"
            p = (p[0] + dx, p[1] + dy)
            elapsed += 1
            radius = max(radius, abs(p[0]), abs(p[1]))
            assert actual == expected, (elapsed, p)
            if j == 12526 + 128 * n:
                assert (p, dx, dy) == ((9 - 2*n, -7 + 2*n), 0, 1)
        k = n + 1
        assert (p, dx, dy) == ((-2*k, 2*k), 0, 1)
        assert elapsed == 128*k*k + 25720*k
        assert len(black) == 8318 + 828*k
        assert 2*n <= radius <= 446 + 2*n
    print(f"{how_many} pairs, {elapsed:,} steps, position {p} north, "
          f"{len(black):,} black cells, maximum radius {radius}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pairs", type=int, default=0,
                        help="also simulate this many complete pairs from step zero")
    args = parser.parse_args()
    if args.pairs < 0:
        parser.error("--pairs must be nonnegative")
    geometry()
    board, after, read, protected = base()
    print("All eight sections pass the endpoint and separation checks.")
    print(f"Pair 0 reads {len(read):,} sites. All {len(protected):,} protected sites are missed.")
    assert reconstruct() == board
    check_mask(board)
    print("All 8,318 starting cells agree across board.txt, the turn words and Lean.")
    if args.pairs:
        simulate(board, args.pairs)
