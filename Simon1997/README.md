# Simon (1997)

This subproject develops the absorption lemma in §4, pp. 398–399 of
Leon Simon, *Schauder estimates by scaling*, Calc. Var. Partial
Differential Equations 5 (1997), pp. 391–407.
[Source](https://link.springer.com/article/10.1007/s005260050072)

[BallCover.v](theories/BallCover.v) proves a finite covering of the
normalised Euclidean subball and transports it by translation and
dilation. The number of centres is independent of the ball.
[BallAbsorption.v](theories/BallAbsorption.v) uses the supremum of the
scaled half-ball quantities, covers the half ball by smaller balls
centred within it, and absorbs the perturbation with a threshold
independent of the additive error.

The formal statement is the Euclidean half-ball case. It allows a
common radius cap for the family of balls and takes subadditivity
only for the finite ball covers used in the proof. This is the
interior absorption step used by Menne (2013), Theorem 3.4.

From the repository root, run `make Simon1997` to build this library and its dependencies.