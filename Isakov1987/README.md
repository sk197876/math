# Isakov (1987)

N. M. Isakov, “A global property of approximately differentiable
functions.” This subproject supplies prerequisites of MK2 Lemma 10.10.
Page references use the English translation.

- [ApproximateJet.v](theories/ApproximateJet.v) gives the approximate jet
  and its Taylor polynomials from Section 1. The approximate remainder
  compares the zeroth component with the Taylor polynomial formed from
  all coefficients, as specified in the printed definition. Its
  exceptional sets consist of points in the punctured domain where
  the Taylor error exceeds the given tolerance.
  [Isakov, §1, pp. 500–501](https://www.mathnet.ru/links/b70d61128b5405806e724282afbcdf16/mzm4871.pdf)
- [UniformGoodSets.v](theories/UniformGoodSets.v) proves the nested
  measurable-set selection in the proof of Theorem 1 on pp. 281–282.
- [CompactJetSelection.v](theories/CompactJetSelection.v) applies Lusin's
  theorem to a finite family of coefficient functions and selects a common
  compact subset of the set of good points, with arbitrarily small loss
  of mass.
- [UniformGoodSetsMeasurable.v](theories/UniformGoodSetsMeasurable.v) applies
  Fubini to sections in increment coordinates. It proves measurability,
  monotonicity and exhaustion for the sets defined by the uniform small-radius
  exceptional mass bound. Exhaustion uses the zero upper density of the
  exceptional sections. The mass selection uses one radius for each Taylor
  tolerance and controls every smaller positive radius at each retained point.
- [CompactTaylorRemainder.v](theories/CompactTaylorRemainder.v) proves that the
  bad Taylor increments and the increments leaving the compact jet set are
  measurable. Their sections have zero upper density at the corresponding
  approximate jet and density points.
- [UniformTaylorGoodSet.v](theories/UniformTaylorGoodSet.v) combines the two
  exceptional sets and selects a measurable good set of the prescribed mass
  for the proof of Theorem 1 on pp. 281–282.
- [PointEvaluationBasis.v](theories/PointEvaluationBasis.v) proves the
  finite point selection in Lemma 1 on p. 284, given the polynomial
  separation property on the lens.
- [PolynomialLensEvaluations.v](theories/PolynomialLensEvaluations.v) uses
  Federer's analytic identity principle to transfer global polynomial
  coefficient uniqueness to the open lens.
- [StablePointEvaluations.v](theories/StablePointEvaluations.v) bounds the
  inverse of the finite evaluation system and proves the factor-two
  coefficient bound when the evaluation points are perturbed.
- [UniformSamplingBalls.v](theories/UniformSamplingBalls.v) takes the
  minimum radius and maximum bound on a finite subcover of the directions.
- [PolynomialSampling.v](theories/PolynomialSampling.v) proves Lemma 1
  for all coordinate monomials of total degree at most \(r\). The proof
  establishes coefficient uniqueness, applies the stable evaluation
  bound and chooses the sample points outside the exceptional set.
  The intermediate estimate uses the Euclidean coefficient norm. Each
  coordinate is bounded by that norm, yielding the printed estimate.
- [TwoCentreGoodLens.v](theories/TwoCentreGoodLens.v) bounds the exceptional
  mass in the two-centre comparison region on p. 282. The intersecting
  open balls contain a half-radius ball at their midpoint, giving the
  explicit volume factor \(2^n\).
- [TwoCentreNormalisation.v](theories/TwoCentreNormalisation.v) translates
  and dilates the comparison region so that the centres are zero and a
  unit vector. The exceptional-set fraction is preserved by the common
  Lebesgue scaling factor.
- [TwoCentreCoefficientBound.v](theories/TwoCentreCoefficientBound.v)
  applies Lemma 1 to the normalised region and obtains the scalar
  coefficient estimate from the two Taylor approximation inequalities.
- [CompactDensityPoints.v](theories/CompactDensityPoints.v) obtains a
  full-measure set of density points of the compact jet set from
  Federer's differentiation theorem.
- [JetIndexBounds.v](theories/JetIndexBounds.v) groups the finitely many
  Taylor monomials by total degree. The bijection identifies the indices
  of Isakov's coordinate polynomials with Federer's symmetric indices.
- [UniformTaylorComparison.v](theories/UniformTaylorComparison.v)
  combines the two uniform exceptional-mass bounds and applies the
  sampling estimate on the normalised lens for each pair of retained
  centres. Translation invariance gives the same exceptional mass in
  the balls about the centres as in increment coordinates.
- [CompactApproximateJet.v](theories/CompactApproximateJet.v) extends the
  finitely many jet coefficients by zero, applies the compact Lusin
  selection, and preserves the approximate Taylor exceptional sets at
  every retained point.
- [DividedCoefficientBounds.v](theories/DividedCoefficientBounds.v)
  relates the coordinate estimates in the proof of Theorem 1 to the
  Euclidean norms and the operator norms of Federer's symmetric forms.
  The estimates retain explicit factors from the target dimension and
  the finite sums over the coordinate indices.
- [PolynomialJet.v](theories/PolynomialJet.v) packages each Taylor
  polynomial as a Federer polynomial function. It verifies its degree,
  evaluation and the Taylor coefficients at its centre.
- [NormalisedJetCoefficients.v](theories/NormalisedJetCoefficients.v)
  computes the coordinate coefficients of the difference of two Taylor
  polynomials in the normalised coordinates. Rescaling back gives the
  bounds for the divided coefficients in the original coordinates.
- [JetWhitneyCondition.v](theories/JetWhitneyCondition.v) turns the
  coefficient estimates into Whitney compatibility on the retained
  compact subsets.
- [FiniteJetExtension.v](theories/FiniteJetExtension.v) proves the
  extension implication of Theorem 1 on measurable sets of finite
  measure. Federer 3.1.14 gives a globally \(C^r\) extension. The proof
  verifies agreement of every printed coordinate derivative on the
  selected compact set, including the value at order zero.
  The compact-set step also gives the Whitney jet before extension.
  Hor 10.10 uses these jets on an intersection over all orders.
- [ApproximateLipschitzJet.v](theories/ApproximateLipschitzJet.v)
  states the linear remainder condition of Section 3 and proves its
  implication for the ordinary approximate jet at order \(r\).
- [UniformLinearRemainder.v](theories/UniformLinearRemainder.v) chooses a
  common coefficient for the order-\(r+1\) remainder and a common radius
  on a set with arbitrarily small measure loss.
- [LinearWhitneyCondition.v](theories/LinearWhitneyCondition.v) applies the
  two-centre comparison to those remainders. The bound on the Taylor
  coefficient of order \(i\) has an extra power of the distance after
  division by the Whitney factor of order \(r-i\). This gives a linear
  Whitney modulus on each selected compact set.
- [LinearWhitneyExtension.v](theories/LinearWhitneyExtension.v) proves
  that the Whitney extension has at most linear growth in its
  order-\(r\) differential near each point of the selected compact set.
  The off-set estimate compares with a nearest compact-set point.
- [LinearRemainderApproximation.v](theories/LinearRemainderApproximation.v)
  applies Federer 3.1.15 to obtain a global \(C^{r+1}\) map that agrees
  with the order-zero coefficient except on a set of arbitrarily small
  Lebesgue measure. This is the value conclusion of the linear-modulus
  case used in Santilli (2019), Theorem 2.11.

[HolderCompactWhitneyJet.v](theories/HolderCompactWhitneyJet.v) proves the
compact selection in the extension direction of Theorem 2 for the power
modulus \(t^\alpha\) with \(0<\alpha<1\). It repeats the uniform selection
and two-centre polynomial comparison of Theorem 1 with the extra power
in the remainder. [HolderWhitneyExtension.v](theories/HolderWhitneyExtension.v)
applies the Whitney partition to the selected polynomials. Near the
compact set it compares the top differential with that at a common
nearest point. Away from the compact set it bounds the next
differential and integrates that bound. The resulting top differential
is locally Hölder of exponent \(\alpha\).
[HolderFiniteJetExtension.v](theories/HolderFiniteJetExtension.v) verifies
agreement of every coordinate derivative on the retained compact set.
This is the power-modulus extension implication with local Hölder
regularity needed for Santilli 2.12 and Hor 10.8.

From the repository root, run `make Isakov1987` to build this library and its dependencies.