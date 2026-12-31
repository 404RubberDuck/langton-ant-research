# Langton’s ant

Turn right on white, left on black. Flip the square, step forward and repeat.

## [The four-lap spiral](four-lap-spiral/)

Every **four laps**, all four sides of the spiral move out by two squares.

<p align="center">
  <a href="https://404rubberduck.github.io/langton-ant-research/four-lap-spiral/watch.html"><img src="four-lap-spiral/spiral.gif" width="312" alt="A red dot traces four interwoven laps of a tall rectangular spiral. The bands widen as the spiral grows."></a><br>
  <a href="https://404rubberduck.github.io/langton-ant-research/four-lap-spiral/watch.html"><strong>Watch interactive simulation</strong></a><br>
  <em>Blue, orange, teal and purple mark successive laps. The ant is red.</em><br>
  <em>After eight laps, the animation advances four laps at a time.</em>
</p>

The first four laps take 485,168 steps. Each new group takes 512 more.

[Starting board](four-lap-spiral/board.txt) ·
[Lean proof](four-lap-spiral/lean/FourLaw.lean)

## [The triple spiral](three-lap-spiral/)

Follow the orange track from right to left through the upper right
corner. It crosses the blue track, then the teal one.

<p align="center">
  <a href="https://404rubberduck.github.io/langton-ant-research/three-lap-spiral/watch.html"><img src="three-lap-spiral/spiral.gif" width="480" alt="One ant traces three interwoven tracks around a square. At the upper right the orange track crosses both the blue and teal tracks."></a><br>
  <a href="https://404rubberduck.github.io/langton-ant-research/three-lap-spiral/watch.html"><strong>Watch interactive simulation</strong></a><br>
  <em>Blue, orange and teal mark successive laps. The ant is red.</em><br>
  <em>After six laps, the animation advances three laps at a time.</em>
</p>

Every **three laps**, all four sides move out by two squares. The
first three laps take 68,720 steps. Each new group takes 384 more.

[Starting board](three-lap-spiral/board.txt) ·
[Lean proof](three-lap-spiral/lean/TriLaw.lean)

## [The double spiral](two-lap-spiral/)

One ant draws both tracks. Watch the upper left corner, where the inner
track becomes the outer one.

<p align="center">
  <a href="https://404rubberduck.github.io/langton-ant-research/two-lap-spiral/watch.html"><img src="two-lap-spiral/spiral.gif" width="392" alt="A red dot traces a growing square spiral counterclockwise. The blue and orange tracks trade places at the upper left corner."></a><br>
  <a href="https://404rubberduck.github.io/langton-ant-research/two-lap-spiral/watch.html"><strong>Watch interactive simulation</strong></a><br>
  <em>Blue and orange mark alternate laps. The ant is red.</em><br>
  <em>After six laps, the animation advances two laps at a time.</em>
</p>

Every **two laps**, all four sides move out by two squares. This continues
forever. In the [original spiral](https://github.com/404RubberDuck/langton-ant),
the same expansion takes one lap.

[Starting board](two-lap-spiral/board.txt) ·
[Lean proof](two-lap-spiral/lean/Twin.lean)

## Reuse

Feel free to use and build on anything we share here. No need to ask first.
Please give credit and follow the [license terms](https://github.com/404RubberDuck/langton-ant-research/blob/main/LICENSE).
