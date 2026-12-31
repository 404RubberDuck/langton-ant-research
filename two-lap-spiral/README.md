# The double spiral

Start with [8,318 black squares](board.txt) and one ant at $(0,0)$ facing
north. After 12,526 steps, the ant has gone around once. Another 13,322
steps bring it to $(-2,2)$, facing north again.

The next two laps repeat the pattern on a larger scale. Each of
the eight straight sections gains 32 steps. The ant keeps winding
outward forever and never settles into a highway of any period.

## Watch it

**[Watch interactive simulation](https://404rubberduck.github.io/langton-ant-research/two-lap-spiral/watch.html)**

For offline use, download [watch.html](watch.html) and open it in a browser.
Use the arrow keys to
step through the first 64 laps or press **N** to finish the current lap.

Choose **Lap colors** to see the path and board together. Blue and
orange show which lap of a pair last visited each square. Dark squares
are black and light squares are white.

For another simulator, each line in [board.txt](board.txt) gives the
$x$ and $y$ coordinates of one black square. East and north are positive.
All other squares start white. Turn right on white or left on black,
flip the square and move one step forward.

## What the spiral rules out

In [§2.1 of blueprint202609’s draft][A], the proposed classification
allows two outcomes from a finite start. Either the ant builds the
104-step highway or it traces a spiral whose sides repeat a particular
32-step pattern and move out two squares per revolution. Here the same
expansion takes **two revolutions**.
The [Lean proof](lean/Classification.lean) shows that no choice of
lap boundaries can make this spiral fit, even if we start counting
arbitrarily late.

Let $R(t)$ be the greatest horizontal or vertical distance from the
starting square reached in the first $t$ steps. The draft [predicts][B]
either $R(t)/t \to 1/52$ or $R(t)/\sqrt{t} \to 1/4$. This board gives

$$
\lim_{t\to\infty}\frac{R(t)}{t}=0
\quad\text{and}\quad
\lim_{t\to\infty}\frac{R(t)}{\sqrt{t}}=\frac{1}{\sqrt{32}}.
$$

The draft [anticipates this slower growth][prediction] for a spiral
that expands by one square per lap on average.

Look at the upper left corner. From one lap to the next, the top
side moves seven squares inward and the left side nine squares
outward. Then the top moves nine out and the left moves seven in.
This exchange repeats forever, contradicting the [prediction][crossing]
that successive laps eventually stop trading places.

This leaves open whether every finite start eventually produces
a highway or some kind of expanding spiral.

## Verify it

From the repository root, use Python 3.10 or later with no extra packages.

```sh
python3 two-lap-spiral/checks/doublecheck.py --pairs 32
```

This compares the board with the [turn sequences](checks/words.txt)
and the starting squares encoded in Lean. It then checks the first
64 laps step by step. The last line should read

```text
32 pairs, 954,112 steps, position (-64, 64) north, 34,814 black cells, maximum radius 508.
```

Lean proves the result for all time independently of Python. The
project pins Lean 4.19.0 and Mathlib v4.19.0. With Lean and Lake
installed, run

```sh
cd two-lap-spiral/lean
lake exe cache get
lake build
```

Use `lake build Twin` for [the spiral alone](lean/Twin.lean).
The full build also checks [the consequences for the draft](lean/Classification.lean),
including the four-sided case of its crossing claim.

The construction uses the 32-step pattern and the comparison of visits
from [the original spiral](https://github.com/404RubberDuck/langton-ant).
AI agents in OpenAI Codex played a central role in the search, proof,
Lean formalization, computational checks, animation and writing.

[A]: https://github.com/blueprint202609/langton-ant-19/blob/672bd0f72cbb617dd7e74e202886397d6bf7c8c0/classification/CLASSIFICATION.ja.md#L151-L156
[B]: https://github.com/blueprint202609/langton-ant-19/blob/672bd0f72cbb617dd7e74e202886397d6bf7c8c0/classification/CLASSIFICATION.ja.md#L402-L406
[prediction]: https://github.com/blueprint202609/langton-ant-19/blob/672bd0f72cbb617dd7e74e202886397d6bf7c8c0/classification/CLASSIFICATION.ja.md#L426
[crossing]: https://github.com/blueprint202609/langton-ant-19/blob/672bd0f72cbb617dd7e74e202886397d6bf7c8c0/classification/CLASSIFICATION.ja.md#L164-L168
