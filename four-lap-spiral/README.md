# The four-lap spiral

Start with [208,649 black squares](board.txt) and one ant at $(0,0)$
facing north. In 485,168 steps the ant winds four times around the same
point. It ends two squares west and two squares north of where it
started, facing north again.

| Lap | Steps in this lap | Where it ends |
| --- | ---: | ---: |
| First · blue | 113,422 | $(537,-481)$ |
| Second · orange | 129,364 | $(433,-431)$ |
| Third · teal | 112,698 | $(570,-512)$ |
| Fourth · purple | 129,684 | $(-2,2)$ |

In the next group of four laps, all four sides of the spiral move out
by two squares. Each lap takes 128 more steps than its counterpart in
the previous group. This continues forever. The ant never settles
into a highway of any period.

## Watch it

**[Watch interactive simulation](https://404rubberduck.github.io/langton-ant-research/four-lap-spiral/watch.html)**

The red dot marks the ant. Each visited square takes the color of the
last lap to pass through it. Dark shades represent black squares and
light shades represent white squares.

The replay covers 2,304 laps. **Auto speed** shows the first eight in
motion and then advances four at a time. Use the arrow keys to step
back or forward, **N** to finish a lap and **4** to see the first four
laps together. For offline use, download [watch.html](watch.html) and
open it in a browser.

In **Shared squares**, pick any two laps in a group. Switch between
**Earlier** and **Later**. The ant enters the same square from the
same direction, turning left on the earlier lap and right on the later
one. Every pair has such a square in every group.

To run the ant elsewhere, each line of [board.txt](board.txt) gives the
$x$ and $y$ coordinates of one black square. East and north are positive.
All other squares start white. Turn right on white or left on black,
flip the square and move one step forward.

## How fast does it grow?

After $k$ groups of four laps, the ant is at $(-2k,2k)$ facing north.
It has taken $256k^2 + 484912k$ steps.

Let $R(t)$ be the greatest horizontal or vertical distance from the
starting square reached in the first $t$ steps. Then

$$
\lim_{t\to\infty} \frac{R(t)}{\sqrt{t}} = \frac{1}{8}.
$$

The same limit holds for the ant’s distance at step $t$, measured along
whichever axis takes it farther from the start. The [triple spiral](../three-lap-spiral/)
grows faster, with constant $1/\sqrt{48}$. It takes three laps to expand
by the same two squares.

## Verify it

From the repository root, run these checks with Python 3.10 or later.
They need only the standard library.

```sh
python3 four-lap-spiral/checks/fourcheck.py
python3 four-lap-spiral/checks/encode.py
```

The first command checks the board against the [turn sequences](checks/words.txt)
and the data in Lean, then simulates the first four laps. It counts
1,003 squares visited by two different laps and none visited by three.
The second command reconstructs all 22 generated Lean files in memory
and compares them byte for byte with the copies here.

To check the whole replay one step at a time, run

```sh
python3 four-lap-spiral/checks/fourcheck.py --groups 576
```

The last line should read

```text
2,304 laps, 364,243,968 steps, position (-1152, 1152) north, 2,616,329 black squares, maximum radius 7,930.
```

Lean checks the infinite run independently of Python. The project pins
Lean 4.19.0 and Mathlib v4.19.0. With Lean and Lake installed, run

```sh
cd four-lap-spiral/lean
lake exe cache get
lake build
```

The build includes a kernel check of all 485,168 steps in the first
group. [FourRun.lean](lean/FourRun.lean) proves that the ant follows
the prescribed turns forever. In [FourLaw.lean](lean/FourLaw.lean),
`lap_times` gives the lap lengths and `revolutions` counts one net
circuit per lap around $(584.5,-3296.5)$. Theorem `shared_squares`
locates the six meetings shown in the replay. Theorems `four_edges`,
`no_highway` and `fourth_growth` prove the expansion, exclude highways
and establish both growth limits.

The construction uses the 32-step pattern from
[the original spiral](https://github.com/404RubberDuck/langton-ant)
and builds on the [double](../two-lap-spiral/) and
[triple](../three-lap-spiral/) spirals. AI agents in OpenAI Codex
played a central role in the search, proof, Lean formalization,
computational checks, animation and writing.
