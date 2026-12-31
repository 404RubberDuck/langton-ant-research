# The triple spiral

Start with [25,568 black squares](board.txt) and one ant at $(0,0)$ facing
north. After 68,720 steps, the ant has made three laps. It is now at
$(2,2)$, facing north again.

| Lap | Steps in this lap | Where it ends |
| --- | ---: | ---: |
| First · blue | 24,910 | $(5,9)$ |
| Second · orange | 21,272 | $(-71,-75)$ |
| Third · teal | 22,538 | $(2,2)$ |

Each lap takes the ant once around the same point inside the spiral.
In the next group of three, all four sides move out by two squares.
Each side gains 32 steps, so each lap takes 128 more steps than its
counterpart in the previous group. This continues forever. The ant
never settles into a highway of any period.

## Watch it

**[Watch interactive simulation](https://404rubberduck.github.io/langton-ant-research/three-lap-spiral/watch.html)**

For offline use, download [watch.html](watch.html) and open it in a browser.
The red dot marks the ant. Dark squares are black and light
squares are white. Each visited square takes the color of the last
lap to pass through it.

Choose **Upper right** and **Show first three laps**. Follow the orange
track from right to left. It meets the blue track near the start of the
bend and the teal track farther along.

Exactly 1,504 steps into the second lap, the ant reaches $(-167,25)$
heading south and turns east. Exactly 1,504 steps into the third lap,
it reaches that same square heading south and turns west. This repeats
two squares farther north and two farther east with each expansion.

Use the arrow keys to move one step at a time or press **N** to finish
the current lap. The replay covers the first 144 laps. With auto speed,
it shows the first six in motion and then advances three laps at a time.

To run the board elsewhere, each line of [board.txt](board.txt) gives
the $x$ and $y$ coordinates of one black square. East and north are
positive. All other squares start white. Turn right on white or left on
black, flip the square and move one step forward.

## How fast does it grow?

Let $R(t)$ be the greatest horizontal or vertical distance from the
starting square reached in the first $t$ steps. For this spiral,

$$
\lim_{t\to\infty} \frac{R(t)}{\sqrt{t}} = \frac{1}{\sqrt{48}}.
$$

The same limit holds for the ant’s distance at step $t$, measured along
whichever axis takes it farther from the start. The [double spiral](../two-lap-spiral/)
grows faster, with constant $1/\sqrt{32}$. It takes two laps to expand by
the same two squares.

## Verify it

From the repository root, run these checks with Python 3.10 or later.
They need only the standard library.

```sh
python3 three-lap-spiral/checks/triplecheck.py --triples 48
python3 three-lap-spiral/checks/encode.py
```

The first command checks the board against the [turn sequences](checks/words.txt)
and the data in Lean, then simulates all 144 laps step by step. It ends with

```text
144 laps, 3,731,712 steps, position (96, 96) north, 63,200 black squares, maximum radius 805.
```

The second reconstructs the two generated Lean files in memory and
compares them byte for byte with the files in this folder.

Lean checks the infinite run independently of Python. The project pins
Lean 4.19.0 and Mathlib v4.19.0. With Lean and Lake installed, run

```sh
cd three-lap-spiral/lean
lake exe cache get
lake build
```

[TriRun.lean](lean/TriRun.lean) proves that the ant makes the prescribed
turns at every step. In [TriLaw.lean](lean/TriLaw.lean), `lap_times` gives
the lap lengths and `revolutions` checks one circuit per lap by counting
signed crossings of a ray. Theorem `shared_squares` locates a square
at each crossing in the upper right. Theorem `three_circuit_spiral`
rules out highways and gives both growth limits.

The construction uses the 32-step pattern from
[the original spiral](https://github.com/404RubberDuck/langton-ant)
and builds on the [double spiral](../two-lap-spiral/). AI agents in
OpenAI Codex played a central role in the search, proof, Lean
formalization, computational checks, animation and writing.
