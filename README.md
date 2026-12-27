# Langton’s ant

Turn right on white, left on black. Flip the square, step forward and repeat.

## [The double spiral](two-lap-spiral/)

One ant draws both tracks. Watch the upper left corner, where the inner
track becomes the outer one.

<p align="center">
  <a href="two-lap-spiral/"><img src="two-lap-spiral/spiral.gif" width="392" alt="A red dot traces a growing square spiral counterclockwise. The blue and orange tracks trade places at the upper left corner."></a><br>
  <em>Blue and orange mark alternate laps. The ant is red.</em><br>
  <em>After six laps, the animation advances two laps at a time.</em>
</p>

Every **two laps**, all four sides move out by two squares. This continues
forever. In the [original spiral](https://github.com/404RubberDuck/langton-ant),
the same expansion takes one lap.

[Starting board](two-lap-spiral/board.txt) ·
[Replay](two-lap-spiral/README.md#watch-it) ·
[Lean proof](two-lap-spiral/lean/Twin.lean)
