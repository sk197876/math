# Menne (2012)

This subproject formalises material from Ulrich Menne, “Decay estimates for
the quadratic tilt-excess of integral varifolds”, *Archive for Rational
Mechanics and Analysis* 204 (2012), pp. 1–83.

| Source | Rocq development |
| --- | --- |
| 3.13, p. 16, and the proof of Lemma 5.7(7), p. 30 | [ProjectionJacobianEstimate.v](theories/ProjectionJacobianEstimate.v) applies Menne (2010), 3.13, in orthonormal coordinates on the two planes. The coarea estimate uses its consequence that the projection Jacobian is at least \(1-m\varepsilon^2\) when the operator norm of the projector difference is at most \(\varepsilon\). |
| Lemma 5.7(7), pp. 30–31 | [DefectProjectionJacobian.v](theories/DefectProjectionJacobian.v) identifies the frame Jacobian with the Jacobian on the Grassmann bundle and constructs Menne’s Radon measure \(\nu\). [DefectGoodRegionJacobian.v](theories/DefectGoodRegionJacobian.v) passes the average operator-norm tilt bound to the tangent planes and proves the measure comparison on the good region. [DefectApproximateJacobian.v](theories/DefectApproximateJacobian.v) identifies the approximate Jacobian of the coordinate projection with the bundle Jacobian on the tangent plane. [DefectWeightedCoarea.v](theories/DefectWeightedCoarea.v) applies Federer 3.2.22(3) to the natural weight. [DefectIntegralCoarea.v](theories/DefectIntegralCoarea.v) identifies its fibre integral with \(\nu(A)\) on the carrier. [DefectAmbientCoarea.v](theories/DefectAmbientCoarea.v) establishes the same identity on the original bounded Borel portion of an integral varifold, using the actual density and projecting away the Hausdorff-null replacement sets. [DefectCoareaForCylinder.v](theories/DefectCoareaForCylinder.v) integrates the full and short fibre bounds and restores the bad-region mass to obtain the cylinder inequality with the coefficients in the paper. [DefectCoareaBorelExtension.v](theories/DefectCoareaBorelExtension.v) passes to arbitrary base subsets by intersecting three Borel covers of equal mass. [DefectBaseMeasures.v](theories/DefectBaseMeasures.v) supplies the regularity of those measures using properness of the projection on the compact bad-region carrier and the finite Lebesgue restrictions. [DefectCoareaAllBases.v](theories/DefectCoareaAllBases.v) combines these results on arbitrary base subsets, with the printed coefficients and the almost-everywhere fibre bounds from the geometric part of the approximation as hypotheses. |
| 2.1, p. 11 | [MultiplePointAverage.v](theories/MultiplePointAverage.v) uses the [Menne (2010), 2.1](../Menne2010/README.md) atomic representation and matching distance. It proves the averaging formula and the sharp Lipschitz bound \(Q^{-1/2}\) in nonzero dimension. [MultiplePointTranslation.v](theories/MultiplePointTranslation.v) translates the atoms and identifies the translated mass with the push-forward. |
| 2.3, p. 12 | [MultiplePointAverageDifferential.v](theories/MultiplePointAverageDifferential.v) applies 2.1 to the affine model from Menne (2010), 2.5. Almost everywhere the approximate differential of the average is the mean of the differentials of the active sheets, with repetitions counted. The ordinary differential of an extension agrees at the density-one points where it exists. |
| Lemma 3.14(2), pp. 16–17, and Lemma 5.7(2), p. 28 | [BadBallMeasurability.v](theories/BadBallMeasurability.v) uses right continuity of closed-ball mass to reduce strict inequalities to rational radii. [ApproximationBadSet.v](theories/ApproximationBadSet.v) proves Borel measurability of \(A\) and \(B\) for Borel cylinders and Borel regular measures finite on bounded sets. Its inputs are the three measures in the bad-ball inequalities. The local varifold identification and the height inclusion are separate obligations. |
| Definition 5.1 and Remark 5.2, pp. 26–27 | [UniversalMeasurability.v](theories/UniversalMeasurability.v) quantifies over measures for which the closed sets are measurable. It proves the Borel-family and preimage laws and applies Federer 2.2.13 to prove universal measurability of continuous images of Borel sets. |
| Lemma 5.5, p. 27 | [NaturalFibreMultiplicity.v](theories/NaturalFibreMultiplicity.v) proves the natural-valued weight specialisation used for integer multiplicities in Lemma 5.7. It counts the unit layers of each weight with Federer 2.10.10 and uses 5.2(4) for the measurability of their images. |
| Lemma 3.14 and Lemma 5.7, pp. 16–17, 28–32 | [Lemma314.v](theories/Lemma314.v) proves Lemma 3.14(1)–(4) in the form given by [Lemma314Statement.v](theories/Lemma314Statement.v). It uses the canonical version of Menne (2010), 3.15, where the domain of the approximating function is \(X_1\). [Lemma57Statement.v](theories/Lemma57Statement.v) states Lemma 5.7 (1)–(7) (`menne2012_5_7_statement`) with the objects \(X_1\), \(X_2\), \(N\), \(B_{a,\varrho}\), \(C_{a,\varrho}\), \(D_{a,\varrho}\); the ambient space is \(\mathbf R^{m+k}\) with \(m + k = n\), and \(p\), \(q\) are any orthogonal projections onto \(T\) and \(T^\perp\). [Lemma57Approximation.v](theories/Lemma57Approximation.v) chooses \(\varepsilon\) and proves from 3.14 that \(\mathscr L^m(N) = 0\), 5.7(2), 5.7(4) (`menne2012_5_7_4_of`) and 5.7(5). As in Menne (2010), 3.15, the height bound in 3.14(2) and 5.7(2) is stated at points of positive upper density. [Lemma57Gamma.v](theories/Lemma57Gamma.v) proves `menne2012_5_7` by supplying Menne's \(\gamma_m\) of Menne (2010), 3.3, the checked multilayer and radial lemmas, and Lemma 3.14. The height estimates of 3.14(5)–(6) and 5.7(8) are documented below. [Lemma57Proof.v](theories/Lemma57Proof.v) proves 5.7(1)–(7) (`menne2012_5_7_of`) from the exact statements of Menne (2010), 3.11, Menne (2009), 2.5, Lemma 3.14 and the isoperimetric constants: (1) with Codex's fibre measurability, (3) in [Lemma57Part3.v](theories/Lemma57Part3.v), (6) with Codex's bad fibre regions, (7) in [Lemma57Part7.v](theories/Lemma57Part7.v) from the coarea estimate transferred to \(V \restriction G(\mathbf B(a, 3\varrho/2))\) ([Lemma57Coarea.v](theories/Lemma57Coarea.v)), 3.11 on open restrictions ([Lemma57ShiftedMass.v](theories/Lemma57ShiftedMass.v)) and the cylinder and cone geometry of [Lemma57Geometry.v](theories/Lemma57Geometry.v) and [ProjectionPairGeometry.v](theories/ProjectionPairGeometry.v). Correction of the proof of (3): 3.10 is applied on \(A(p(z)) \cap \{x : \Theta^{*m}(\lVert V\rVert, x) > 0\}\), since points of density zero need not have good balls. The radius \(r\) is general (no normalisation \(r = 1\)); the conditions \(\varepsilon \le (4Qn)^{-1}\) and \(\varepsilon \le 1\) give Menne's two inequalities for \(1 - n\varepsilon^2\) with \(m\delta^2\) in place of \(n\varepsilon^2\); conditions used only in (8), (9) are omitted. [Approximation315Balls.v](theories/Approximation315Balls.v) holds the first steps of the proof of Menne (2010), 3.15 (the basic properties of the points of \(A\), the corrected inclusion of 3.15(4)), used by (3). |
| Lemma 5.7(1), pp. 28, 30 | [GoodFibreMeasurability.v](theories/GoodFibreMeasurability.v) removes the projection of the points failing the natural-density condition and applies 5.5 to the remaining fibre sums. [NaturalDensityStrata.v](theories/NaturalDensityStrata.v) establishes the Borel strata of the actual common density by using the lower-density sublevels and upper-density levels. [FibreDensityMeasurability.v](theories/FibreDensityMeasurability.v) uses these strata to prove universal measurability of \(X_1\) and \(X_2\) for a Borel good set and a Borel regular weight measure finite on bounded sets. [NaturalFibreExceptionNull.v](theories/NaturalFibreExceptionNull.v) projects the Hausdorff-null density exception of an integral varifold to a Lebesgue-null subset of the base. [FibrePartitionFromBound.v](theories/FibrePartitionFromBound.v) deduces the nullity of the remaining base set once the geometric estimate gives a bound of \(Q\) on almost every fibre. |
| Lemma 5.7(6), p. 28 | [BadFibreRegions.v](theories/BadFibreRegions.v) defines the local bad set and the base and cylinder defect sets. It proves their Borel or universal measurability from the corresponding conclusions for \(B\) and \(X_1\) in 5.7(1)–(2) and from the Borel cylinder and base ball. |
| Lemma 5.7(7), p. 31 | [ShiftedDefectBalls.v](theories/ShiftedDefectBalls.v) proves that the balls centred on the segment from the short-fibre point to the base centre are nested and that their volume increments bound the increments on each fibre set. [ShiftedDefectVolume.v](theories/ShiftedDefectVolume.v) deduces continuity. [ShiftedDefectSelection.v](theories/ShiftedDefectSelection.v) uses density and the intermediate value theorem to select a ball with positive full-fibre volume at most half the short-fibre volume. The inputs include a full and short partition up to null sets and positive full-fibre volume on the base ball, as supplied by the multilayer estimate and coarea in the paper. |
| Lemma 5.7(7), pp. 31–32 | [FivefoldDefectCover.v](theories/FivefoldDefectCover.v) proves the bound for a bounded-radius family of balls carrying the per-ball estimates. It uses Federer 2.8.4–2.8.5 to select disjoint original balls whose fivefold enlargements cover the set in question. [DefectMassArithmetic.v](theories/DefectMassArithmetic.v) gives the large- and small-bad-mass calculations with the printed constant \(3+2Q+(12Q+6)5^m\). The coarea inequality and the existence of the short-fibre covering balls are separate premises for this part of the proof. |
| §7.1, pp. 39–40 | `ConstantCoefficientSystem.v` specifies the strongly elliptic coefficient form and the signed weak equation. The bilinear bound uses Federer's form-norm theorem. |
| Lemma 7.6, p. 41 | [AdjointLaplaceDirichlet.v](theories/AdjointLaplaceDirichlet.v) proves existence for the unit-ball Laplace system at the finite exponent above the dimension used in MK2 Lemma 6.11. It retains the signed weak equation and the zero-trace property of the same solution. The proof invokes [Giusti (2003), §10.4](../Giusti2003/README.md), pp. 368–370, for the Dirichlet \(W^{2,p}\) estimate. The general constant-coefficient case remains open. |
| Lemma 7.8, p. 42 | `AdjointTestLimit.v` proves the mixed-energy limit and its distribution bound given the bounded-gradient approximating tests. The adjoint construction uses 7.6 and Gilbarg–Trudinger 7.26(ii). [AdjointContraction.v](theories/AdjointContraction.v) contracts the support and transports the gradient-length bound with the inverse scale factor. [AdjointContractionLp.v](theories/AdjointContractionLp.v) proves the exact finite-exponent norm factor. [AdjointContractionSmoothing.v](theories/AdjointContractionSmoothing.v) constructs the convolution test for an integrable adjoint representative and a smooth kernel supported inside the contraction margin. [AdjointContractionGradient.v](theories/AdjointContractionGradient.v) proves the weak gradient identity under centered contraction. [AdjointWeakConvolution.v](theories/AdjointWeakConvolution.v) proves that the convolved weak gradient is the actual differential of the smoothed map. [AdjointBoundedGradientTests.v](theories/AdjointBoundedGradientTests.v) combines these identities with the positive-kernel bound to obtain the pointwise gradient bound for the constructed tests. [AdjointBoundedLpError.v](theories/AdjointBoundedLpError.v) estimates finite-exponent errors from bounded \(L^1\) errors. [AdjointContractionLimit.v](theories/AdjointContractionLimit.v) proves continuity in \(L^1\) of the scaled contraction on the closure of compact Lipschitz fields, using the explicit estimate in [AdjointContractionError.v](theories/AdjointContractionError.v). [AdjointSmoothingMass.v](theories/AdjointSmoothingMass.v) proves conservation of the integral under positive unit convolution. [AdjointSmoothingLimit.v](theories/AdjointSmoothingLimit.v) proves (L^1) convergence using its norm bound and approximation by compact Lipschitz fields. [AdjointTestApproximation.v](theories/AdjointTestApproximation.v) constructs a single smooth test with arbitrarily small (L^1) errors for the function and the weak gradient and with the pointwise gradient bound. [AdjointLoneDensity.v](theories/AdjointLoneDensity.v) obtains compact Lipschitz density for the whole-space summable representatives from Federer 4.1.5. [AdjointSummableTests.v](theories/AdjointSummableTests.v) applies the contraction and smoothing to the zero extension and its summable bounded weak gradient. [AdjointTestSequence.v](theories/AdjointTestSequence.v) chooses tests with summable (L^1) gradient errors and derives almost-everywhere convergence. [AdjointTestEnergy.v](theories/AdjointTestEnergy.v) derives measurability and passes to the mixed-energy bound for that sequence. [AdjointEssentialLpError.v](theories/AdjointEssentialLpError.v) upgrades bounded errors to finite-exponent errors under essential bounds. [AdjointReverseEnergy.v](theories/AdjointReverseEnergy.v) passes the adjoint equation to the original field through (L^1) limits of tests and gradients. [AdjointTestedPairing.v](theories/AdjointTestedPairing.v) gives the bound on the signed pairing with a compact test. [AdjointCoordinateGradient.v](theories/AdjointCoordinateGradient.v) converts the weak coordinate derivatives of the zero extension to the gradient pairing used in the contraction. [AdjointTestValueBound.v](theories/AdjointTestValueBound.v) bounds the value of the compact test by its gradient bound. [AdjointLpApproximation.v](theories/AdjointLpApproximation.v) obtains approximation in the finite-exponent value and gradient norms and retains the uniform gradient bound. [AdjointDirichletExtension.v](theories/AdjointDirichletExtension.v) supplies the summability and essential bounds for the zero extension. [AdjointBallZeroTrace.v](theories/AdjointBallZeroTrace.v) applies the coordinate closure criterion to that approximation. The final duality estimate remains open. |

For Menne (2010), proof of Lemma 3.15(3) and (5), pp. 393 and
395–396, [Approximation315CoareaCompact.v](theories/Approximation315CoareaCompact.v)
identifies the projection Jacobian measure on a compact restriction of
the local varifold. [Approximation315Coarea.v](theories/Approximation315Coarea.v)
sums Federer 3.2.22(3) over disjoint Borel pieces in an exhaustion of
the open set. The fibre integral uses the natural multiplicity of the
original varifold. The same formula gives the null-preimage implication
in (5) wherever the lower comparison with varifold weight holds.
[Approximation315JacobianBound.v](theories/Approximation315JacobianBound.v)
uses differentiation of the plane averages and Menne 3.13 to prove the
lower comparison on the compact cuts and then on the open domain.
[Approximation315GoodJacobian.v](theories/Approximation315GoodJacobian.v)
uses the small-ball tilt inequalities on the good set to obtain the
comparison and the null lift. The full and short fibre counts in
[Approximation315CoareaEstimate.v](theories/Approximation315CoareaEstimate.v)
give the coarea estimate on Borel base sets. Equal-mass Borel hulls for
the three terms on the right extend it to arbitrary base sets.
[Approximation315CylinderCoarea.v](theories/Approximation315CylinderCoarea.v)
applies this to the sets in 3.15 with the coefficient \(1-n\varepsilon^2\).

[Approximation315Defect.v](theories/Approximation315Defect.v) proves
the estimate of Menne (2010), 3.15(3), with its printed constant. It uses
the preceding coarea and full-fibre bounds and the application of
Lemma 3.11 to a horizontally shifted full fibre in
[Approximation315ShiftedMass.v](theories/Approximation315ShiftedMass.v).
[Approximation315ShortBall.v](theories/Approximation315ShortBall.v)
selects an inset ball at each short-fibre density point using the ratio
of full and short volumes. [Approximation315BallSelection.v](theories/Approximation315BallSelection.v)
and [Approximation315ShortCover.v](theories/Approximation315ShortCover.v)
select disjoint balls by Federer 2.8.5 and sum the fivefold enlarged
volumes. [Approximation315DefectEstimate.v](theories/Approximation315DefectEstimate.v)
then combines the bound for the short-fibre set with the coarea bound
for the missing base and its lift.

[Approximation315ClosureNull.v](theories/Approximation315ClosureNull.v)
proves both null-measure conclusions of Menne (2010), 3.15(5), from
Lemma 3.11 and the preceding fibre estimates in the proof of 3.15.
[Approximation315LimitFibre.v](theories/Approximation315LimitFibre.v)
uses the Lipschitz extension of the multivalued graph to identify the
limiting centres. [Approximation315GoodLimit.v](theories/Approximation315GoodLimit.v)
proves that limits of positive-upper-density good points lie in the good
set by openness of the strict bad-ball conditions. This supplies the
closure inclusion used on p. 395. [Approximation315FibreMass.v](theories/Approximation315FibreMass.v)
applies 3.11 to the full fibres with loss \(1/4\), using zero displacement
here. [Approximation315FibreMassLimit.v](theories/Approximation315FibreMassLimit.v)
and [Approximation315FiniteDensity.v](theories/Approximation315FiniteDensity.v)
pass this bound to the limiting balls and then to the sum of the upper
densities. [Approximation315ClosureShort.v](theories/Approximation315ClosureShort.v)
uses the resulting lower bound \(Q-1/4\) to exclude short fibres from
the closure. [Approximation315ClosureGeometry.v](theories/Approximation315ClosureGeometry.v)
uses (4) to place the part of \(H\) over the closure in the good set, where
the coarea comparison lifts the base nullity to varifold weight.

[Approximation315Tangent.v](theories/Approximation315Tangent.v) proves
the strong affine approximation and tangent identity of Menne (2010),
3.15(7)(a)(b), p. 399, from the Lipschitz bound and graph identity in
(1) and (4). [Approximation315ExtendedSheets.v](theories/Approximation315ExtendedSheets.v)
extends the countable sheets of 2.5(1) with their Lipschitz bound and
retains their domains and counting identity. [Approximation315SheetDerivatives.v](theories/Approximation315SheetDerivatives.v)
uses ordinary differentiation of the extensions at density points of
the sheet domains to identify the approximate derivatives in 2.5(2).
[Approximation315CoordinateSections.v](theories/Approximation315CoordinateSections.v)
and [Approximation315SheetChart.v](theories/Approximation315SheetChart.v)
give the ambient chart \(y \mapsto \pi^* y + \sigma^* u(y)\) and its
derivative. [Approximation315ChartTangent.v](theories/Approximation315ChartTangent.v)
applies Federer 3.2.17 to the chart and Allard 3.5(1)(b) to identify its
tangent with the tangent of the varifold weight. [Approximation315SheetTangents.v](theories/Approximation315SheetTangents.v)
uses the common set of almost-everywhere properties for the countable
family of sheets and the tangent cone of the strong affine graph.
[Approximation315TangentAll.v](theories/Approximation315TangentAll.v)
assembles all four conclusions of 3.15(7) from the graph and Lipschitz
bounds. [Approximation315SheetGap.v](theories/Approximation315SheetGap.v)
applies Allard 8.9(5) to each sheet and the reference plane.
[Approximation315TangentSlope.v](theories/Approximation315TangentSlope.v)
identifies the maximum over the sheets with the maximum over the
varifold fibre and keeps the factor \(Q(1+(\operatorname{Lip} f)^2)\).

[Approximation315HalfBalls.v](theories/Approximation315HalfBalls.v)
and [Approximation315HalfCover.v](theories/Approximation315HalfCover.v)
follow the inset-ball argument of Menne (2010), 3.15(6), pp. 396–398, and
Menne (2012), 5.7(8), pp. 33–35. The balanced balls cover outside the
closure of the full-fibre set after enlargement by a factor of five.
The null set between that set and its closure is already covered by
3.15(5). [Approximation315HeightDistribution.v](theories/Approximation315HeightDistribution.v)
compares the strict superlevel masses in each of the two collections of
balls in the proof. [Approximation315HeightNear.v](theories/Approximation315HeightNear.v)
gives the comparison with a nearby full fibre for a horizontal
\(Q\) valued plane. [Approximation315EssentialHeight.v](theories/Approximation315EssentialHeight.v)
finds a point whose height is bounded by the essential supremum in a
slightly enlarged inset ball, as in the final estimate of 3.15(6).
[Approximation315PlaneSupremum.v](theories/Approximation315PlaneSupremum.v)
applies this to the actual multiple-valued approximation and proves
the printed supremum bound through (4).
[Approximation315HeightMass.v](theories/Approximation315HeightMass.v)
proves observation (ii) in the finite-exponent argument, by applying
3.12(1) with the common transverse shift at the selected full fibre.
[Approximation315HalfCoverMass.v](theories/Approximation315HalfCoverMass.v)
bounds the volume of the disjoint balanced balls by twice the missing
base volume.
[Approximation315FullHeightCoarea.v](theories/Approximation315FullHeightCoarea.v)
proves the superlevel comparison on the full-fibre part. The enlarged-ball
estimates for the comparison plane are in
[Approximation315HeightPlaneCover.v](theories/Approximation315HeightPlaneCover.v).
[Approximation315HeightStepBound.v](theories/Approximation315HeightStepBound.v)
proves the (L^q) bound for twice the selected radius on each disjoint
base ball. [Approximation315FiniteHeight.v](theories/Approximation315FiniteHeight.v)
combines the three superlevel estimates and the step-function norm.
It uses the allowed reduction of the internal (L) to (1/(Q+1)) or
less and retains (L) in the transverse height estimate. This gives a
coefficient of the missing volume that depends only on the dimension
as in the statement of 3.15(6).
[Approximation315HeightCoverNorm.v](theories/Approximation315HeightCoverNorm.v)
selects the inset balls and assembles the estimates from the full
fibres and the two collections of enlarged balls.
[Approximation315PlaneHeight.v](theories/Approximation315PlaneHeight.v)
applies that argument to the distance to the horizontal comparison
plane and combines it with the supremum bound. It takes the preceding
graph, coarea and null-lift assertions and the use of 3.12(1) on the
full fibres as hypotheses.

[Approximation315FibreEstimates.v](theories/Approximation315FibreEstimates.v)
combines the fibre, coarea and nearby-point estimates for 3.15(1)–(5).
[Approximation315.v](theories/Approximation315.v) chooses the constants in
the order of the proof and proves all seven conclusions using the checked
Menne (2010) lemmas. Its canonical-fibre version also gives the null base
exception, the coarea bound on the full fibres and the mass bound around
the positive fibre points used in the 2012 paper.

[Lemma314HeightTransfer.v](theories/Lemma314HeightTransfer.v) transfers
the height, near-fibre and graph conclusions of Menne (2010), 3.15(4),
and the two null measures of 3.15(5) to Menne (2012), 3.14(5)(6).
The coordinate base sets agree and the fibre density requirement
determines the same multiple point in both papers. As in 3.15, the
inclusion of points of A in H uses positive upper density.

[Lemma57ComparisonDistance.v](theories/Lemma57ComparisonDistance.v)
constructs the vertical infimum in 5.7(8) and proves its Lipschitz bound
by transporting a comparison point to the other projection fibre.
[Lemma57ComparisonHeight.v](theories/Lemma57ComparisonHeight.v)
takes a maximum over the atoms of each multiple point and uses an
optimal matching to prove the printed Lipschitz bound for that maximum.
[Lemma57ComparisonNear.v](theories/Lemma57ComparisonNear.v) applies
that distance estimate to a nearby full fibre.
[Lemma57HeightCoverCases.v](theories/Lemma57HeightCoverCases.v) proves
the two strict-superlevel comparisons in 5.7(8), with the threshold
(24t_i) and step function equal to (t_i) on the selected ball.
[Lemma57HeightEstimate.v](theories/Lemma57HeightEstimate.v) proves
the two Lipschitz bounds and the height inequality of 5.7(8) on the
specified subcylinder for every exponent from 1 through infinity. The
proof uses the full-fibre coarea bound on the good base, the null lift
of its closure difference, and the two classes of enlarged balls on
its complement. The mass bound on enlarged balls comes from Menne
(2010), 3.12(1). The theorem takes these preceding fibre and coarea
estimates as hypotheses. It chooses the admissible deficit from the
two radius factors and bounds the height coefficient by an explicit
function of the base dimension.

[Lemma57Height.v](theories/Lemma57Height.v) proves `menne2012_5_7_8`
from the varifold and cylinder hypotheses of Lemma 5.7. It supplies
the fibre and coarea estimates using Menne (2010), 3.15, and their
transfer to 3.14(5)(6). The deficit threshold depends only on the base
dimension and the two cylinder margins. The proof uses a smaller
internal density margin and Lipschitz bound, and applies the ball
estimates for the resulting larger good set to the restriction of the
weight to the stated good set. The conclusion allows any positive good
set tolerance up to the tolerance chosen in the theorem. The distance
and maximum are given by their defining properties, with existence
proved in `Lemma57ComparisonDistance.v` and
`Lemma57HeightLipschitz.v`. Part (9) is still open.

[InterpolationWeakConvex.v](theories/InterpolationWeakConvex.v) proves
the scalar weak estimate at \(\zeta=1\) used in 6.1. The proof takes the
limit through interior convex domains and their averaging subsets.
[InterpolationStrongPotential.v](theories/InterpolationStrongPotential.v)
integrates the square of the order-one potential from the proof of 6.1
using O’Neil 2.6. For \(m>2\) and output exponent two,
[InterpolationSmoothStrongMean.v](theories/InterpolationSmoothStrongMean.v)
and [InterpolationVectorStrongMean.v](theories/InterpolationVectorStrongMean.v)
apply the potential bound to smooth scalar and vector deviations from
the mean over a measurable averaging subset. The scalar statement also
gives the bound in seminorm form.
[InterpolationStrongLoneLimit.v](theories/InterpolationStrongLoneLimit.v)
passes a uniform bound on the scalar square norm to the \(L^1\) limit.
[InterpolationWeakLpRegularisation.v](theories/InterpolationWeakLpRegularisation.v)
records the regularisation step for \(\zeta>1\). It identifies the smooth
majorant of the gradient with the convolution of the zero-extended
majorant. The same function therefore has the pointwise derivative bound
on the interior and the \(L^\zeta\) bound from Gilbarg and Trudinger 7.13.
[InterpolationWeakStrongInterior.v](theories/InterpolationWeakStrongInterior.v)
passes the strong scalar estimate to weak derivatives on an interior
convex domain. [InterpolationWeakStrongConvex.v](theories/InterpolationWeakStrongConvex.v)
exhausts the original domain and recovers the prescribed subset mean.
The exhaustion uses averaging subsets of at least half the original
measure, which gives an explicit factor of two in the constant.
[InterpolationDisjointBands.v](theories/InterpolationDisjointBands.v)
shows that the sum of the \(L^1\) gradient costs of the dyadic bands is
at most the original gradient cost.
[InterpolationEndpointStrongZero.v](theories/InterpolationEndpointStrongZero.v)
uses those costs to prove the strong scalar \(W^{1,1}\) bound for bounded
nonnegative functions that vanish on an averaging subset of positive
volume. Its conclusion uses the \(L^{m/(m-1)}\) norm on the convex domain.
[InterpolationEndpointCenteredCutoff.v](theories/InterpolationEndpointCenteredCutoff.v)
constructs the positive part of the absolute deviation above the chosen
level and bounds its weak gradient by the original gradient.
[InterpolationEndpointCenteredLevel.v](theories/InterpolationEndpointCenteredLevel.v)
chooses the cutoff from the weak estimate. The sublevel set contains at
least half the domain’s measure, and the proof gives the exact volume
factor multiplying the cutoff in the strong estimate.
[InterpolationEndpointCentered.v](theories/InterpolationEndpointCentered.v)
uses that sublevel as the zero set for the truncated deviation. Adding
the bounded part and sending the cutoff tolerance to zero gives the
strong centered scalar endpoint for bounded functions.

[InterpolationBallIntersection.v](theories/InterpolationBallIntersection.v)
proves 6.2 with the centre chosen in the paper. The open ball of half
the smaller radius lies in the intersection of the original ball and
the ball centred at the given interior point. This supplies the lower
volume bound in the covering proof of 6.3.

[InterpolationBallCover.v](theories/InterpolationBallCover.v) proves
the finite covering step of 6.3. Maximal disjoint half-radius insets
give coverage by the corresponding full-radius insets. Each inset
meets at most \(2^{4m}\) of the others, using the lower volume from
6.2 and the enclosing ball of radius \(3\rho\).
[InterpolationFiniteMeasureHolder.v](theories/InterpolationFiniteMeasureHolder.v)
proves the local volume factor for decreasing the integrability
exponent by Hölder's inequality. [InterpolationCoverLp.v](theories/InterpolationCoverLp.v)
applies the finite covering bounds to the original power integrals of
the functions on the patches and on the whole domain.
[InterpolationEndpointPatch.v](theories/InterpolationEndpointPatch.v)
restores the mean in the scalar endpoint estimate on a convex patch. Its
second term uses the actual absolute integral over the averaging subset.
[InterpolationScalarStrongPatch.v](theories/InterpolationScalarStrongPatch.v)
and [InterpolationEndpointLtwoPatch.v](theories/InterpolationEndpointLtwoPatch.v)
give the two scalar convex-patch bounds needed in Hor 9.22. They use
the centred estimate from 6.1 and bound the restored mean by the
\(L^1\) norm on the averaging set.
[InterpolationBallNormAssembly.v](theories/InterpolationBallNormAssembly.v)
adds the patch bounds using the two covering multiplicities for the
whole ball and the averaging set.
[InterpolationWeakStrongBall.v](theories/InterpolationWeakStrongBall.v)
and [InterpolationWeakEndpointBall.v](theories/InterpolationWeakEndpointBall.v)
prove the scalar ball estimates of 6.3 for \(q=s=2\), \(\xi=1\) and
\(\zeta=2m/(2+m)\). The case \(m=2\) uses the bounded scalar endpoint.
Both restrict the given weak derivative to the convex insets and use
the measure of the original ball's omitted set to bound their constants.

The near-identity variable-coefficient estimate used by `hor.tex` is
[Menne (2013), Theorem 3.2](../Menne2013/README.md), from “Second order rectifiability of integral
varifolds of locally bounded first variation”. Its proof uses the
zero-trace \(W^{1,p}\) estimate of Giusti (2003), Theorem 10.15, and a
Neumann series. Those results belong to their own source subprojects.

[AdjointBoundedValueApproximation.v](theories/AdjointBoundedValueApproximation.v)
uses the contraction and convolution in 7.8 to approximate bounded
measurable dual fields in \(L^1\) by smooth compact tests on the ball.
The approximants retain the original value bound, which permits the
weighted limit in the final duality step of MK2 Lemma 6.11.

For 2.6, the trace of the vertical test against the graph tangent
projection is expressed in base coordinates. The determinant
coefficient of the affine Gram variation gives the actual derivative
of its positive square root. Coordinate matrices implement these
calculations through the intrinsic determinant, trace and adjoint.
[GraphVariationTrace.v](theories/GraphVariationTrace.v) ·
[GraphVariationDeterminant.v](theories/GraphVariationDeterminant.v) ·
[GraphVariationCoordinates.v](theories/GraphVariationCoordinates.v) ·
[GraphVariationAreaDerivative.v](theories/GraphVariationAreaDerivative.v)
The tangent projector formula for the image of the graph differential
uses the corresponding chart calculation in Simon 7.1.
[GraphVariationProjection.v](theories/GraphVariationProjection.v)

From the repository root, run `make Menne2012` to build this library and its dependencies.