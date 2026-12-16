# Menne (2013)

This subproject develops Theorem 3.2, p. 722, of Ulrich Menne, “Second
order rectifiability of integral varifolds of locally bounded first
variation”, *Journal of Geometric Analysis* 23 (2013), pp. 709–763.
[Source](https://doi.org/10.1007/s12220-011-9261-5)

- [GradientFunctional.v](theories/GradientFunctional.v) shows that the
  negative-norm bound defines a single-valued functional on the image
  of the test gradient. Hahn–Banach extends it with the same bound on
  the ambient seminormed space.
- [GradientRepresentation.v](theories/GradientRepresentation.v) represents
  the extended functional by a measurable vector field. The finite
  orthonormal coordinates use Federer's scalar (L^p) representation.
  Testing along the direction of the field recovers the original bound
  for the Hilbert-length norm, with the sign of the printed weak equation.
- [NearIdentity.v](theories/NearIdentity.v) gives the Neumann reduction
  in an abstract Banach algebra. When the norm of the relative
  perturbation is at most one half, the inverse has norm at most twice
  that of the initial inverse.

- [NearIdentityLoad.v](theories/NearIdentityLoad.v) transfers the
  coefficient difference to the represented divergence load. The
  decomposition preserves the sign of the tested equation.
- [NearIdentityLoadNorm.v](theories/NearIdentityLoadNorm.v) bounds the
  corrected load by the original load norm plus the small coefficient
  factor times the gradient norm.
- [UnitBallNearIdentityEstimate.v](theories/UnitBallNearIdentityEstimate.v)
  applies [Giusti, Theorem 10.15](../Giusti2003/README.md) to the corrected
  load and absorbs the gradient term. It proves the a priori assertion
  on the unit ball for finite \(p\geq2\), with quadratic zero-trace
  approximation of the gradient and a represented divergence load.
  This covers the exponent \(p=2m\) in [MK2 6.11](../Kolasinski2026hor/README.md).

[UnitBallNearIdentityStep.v](theories/UnitBallNearIdentityStep.v)
uses Giusti’s actual Laplace solution for a divergence load to construct
one iterate of the near-identity Dirichlet equation. It controls the
finite-exponent norm of its weak gradient.
[NearIdentityFluxDifference.v](theories/NearIdentityFluxDifference.v)
proves the quadratic moment bound on the difference of two corrected
loads with the same inhomogeneous term.

The general existence conclusion and the passage to exponents below two
by duality remain open.

[UnitBallNearIdentityContraction.v](theories/UnitBallNearIdentityContraction.v)
identifies a difference of two iterates with the Laplace solution for
the difference of the corrected loads, almost everywhere.
[UnitBallNearIdentitySequence.v](theories/UnitBallNearIdentitySequence.v)
constructs the Neumann iteration from zero, with the uniform finite-exponent
gradient bound and the geometric estimate for the quadratic moments of
successive gradient differences.
[GeometricLpGradientLimit.v](theories/GeometricLpGradientLimit.v) sums
the geometric error in the actual quadratic distance and passes the
finite-exponent bound through Fatou's lemma.
[UnitBallNearIdentityLimit.v](theories/UnitBallNearIdentityLimit.v)
applies this to the Neumann iteration on the unit ball, obtaining
the strongly convergent sequence and its bounded gradient limit.
[QuadraticGradientLimit.v](theories/QuadraticGradientLimit.v)
recovers the actual square integrals of the errors from strong
convergence. [UnitBallNearIdentityEquation.v](theories/UnitBallNearIdentityEquation.v)
passes the divergence-form equation to that gradient limit by
testing against compact smooth vector fields.
[DirichletGradientCoordinateMoments.v](theories/DirichletGradientCoordinateMoments.v)
identifies the quadratic quotient distance with the actual Hilbert
gradient distance. [UnitBallGradientApproximants.v](theories/UnitBallGradientApproximants.v)
constructs compact smooth approximants of the limit gradient.
[DirichletGradientClosureLimit.v](theories/DirichletGradientClosureLimit.v)
uses the closed gradient space to obtain the quadratic zero-trace
primitive. [UnitBallNearIdentitySolution.v](theories/UnitBallNearIdentitySolution.v)
combines these results on the original unit ball.
[DirichletValueHigherLp.v](theories/DirichletValueHigherLp.v) and
[UnitBallSobolevDirichlet.v](theories/UnitBallSobolevDirichlet.v)
give the first Sobolev space of exponent `p` when `p` exceeds the
space dimension.

[UnitBallDirichletGradientClosure.v](theories/UnitBallDirichletGradientClosure.v)
exposes the compact gradient approximants used by the unit-ball solution.
[BallAffineIntegralTransport.v](theories/BallAffineIntegralTransport.v)
and [BallAffineGradientNorm.v](theories/BallAffineGradientNorm.v)
give the signed integral and Lp norm changes.
[BallAffineTestTransport.v](theories/BallAffineTestTransport.v)
and [BallDirichletGradientClosure.v](theories/BallDirichletGradientClosure.v)
carry both the compact approximants and the tested equation to the original ball.
[BallNearIdentitySolution.v](theories/BallNearIdentitySolution.v) gives
the same estimate on every ball for (p\geq2) above the domain dimension.
The load and gradient norms have reciprocal factors under rescaling.
The zero trace is realized in the quadratic Sobolev space of the original ball.
The same construction records the exact quadratic Poincaré bound on the
solution values and retains the compact gradient approximants used to test
the equation at the solution.

## Theorem 3.4, pp. 723–724

[InteriorAbsorption.v](theories/InteriorAbsorption.v) gives the second
reduction in the interior estimate. It absorbs the near-identity term
with [Simon’s half-ball covering lemma](../Simon1997/README.md) and
retains the scaling exponent \(m+1-m/p\). The hypotheses specify the
local gradient estimate and finite-cover subadditivity used in the
reduction. [InteriorGradientMeasure.v](theories/InteriorGradientMeasure.v)
proves the finite-cover bound for the actual restricted gradient norms.
The supremum over measurable subsets supplies the same values on balls
and a monotone function on arbitrary subsets for the covering argument.

[InteriorGradientAbsorption.v](theories/InteriorGradientAbsorption.v)
gives the absorbed half-ball inequality for the actual restricted
gradient norms, assuming the local estimate of the second reduction.

[InteriorHarmonicComparison.v](theories/InteriorHarmonicComparison.v)
subtracts two weak solutions with the same frozen load and obtains the
smooth homogeneous representative by Federer 5.2.6.
[InteriorQuadraticLoneEstimate.v](theories/InteriorQuadraticLoneEstimate.v)
and [HarmonicValueJet.v](theories/HarmonicValueJet.v) use a weighted
maximum and the order-zero Hilbert jet.
[InteriorHarmonicValueEstimate.v](theories/InteriorHarmonicValueEstimate.v)
and [InteriorHarmonicGradientEstimate.v](theories/InteriorHarmonicGradientEstimate.v)
use the centred estimates of Federer 5.2.5 through Giusti (10.30)–(10.31).
This supplies the harmonic step for which Menne cites the convolution
argument using Gilbarg–Trudinger 2.8 and 2.10.
[InteriorLoneRestriction.v](theories/InteriorLoneRestriction.v) and
[InteriorHarmonicHalfBall.v](theories/InteriorHarmonicHalfBall.v) recenter
the estimate, and [InteriorHarmonicLpEstimate.v](theories/InteriorHarmonicLpEstimate.v)
gives the half-ball gradient bound with exponent \(-m-1+m/p\).

[InteriorCorrectedLaplaceData.v](theories/InteriorCorrectedLaplaceData.v)
puts the coefficient error into the represented load of the frozen
Laplace equation and proves the corresponding (L^p) load bound.

[InteriorPerturbedEstimate.v](theories/InteriorPerturbedEstimate.v)
subtracts the zero-trace Laplace correction and applies the homogeneous
half-ball estimate to the resulting representative. Hölder’s inequality
and the quadratic Poincaré bound give the required value estimate for
the correction, with the original ball radius. The inequality includes
the coefficient error times the original gradient norm, ready for
Simon’s absorption argument.

[InteriorEnergyTesting.v](theories/InteriorEnergyTesting.v) extends
the tested equality to the quadratic limit of compact test gradients.
[InteriorDirichletStability.v](theories/InteriorDirichletStability.v)
uses the coercivity and the upper bound of the coefficient field to
control the quadratic norm of the Dirichlet correction.
[InteriorApproximationEnergy.v](theories/InteriorApproximationEnergy.v)
applies this to the difference between the original gradient and a
chosen approximation, in the homogeneous case used by MK2.

[InteriorLpAbsorption.v](theories/InteriorLpAbsorption.v) uses Simon’s
lemma with the actual restricted norms and weak equation on each
subball. This yields the half-ball estimate for an existing Lp gradient,
with the coefficient error absorbed under the smallness hypothesis.
[InteriorApproximationCorrection.v](theories/InteriorApproximationCorrection.v)
solves the approximating Dirichlet problem from the first reduction of
the proof. Its homogeneous equation and its quadratic gradient and value
bounds follow from the tested equation and the Poincaré estimate.

[InteriorScalarApproximation.v](theories/InteriorScalarApproximation.v)
uses the Gilbarg–Trudinger interior mollification on an intermediate
ball. The classical derivatives are bounded on the closed inner ball.
[InteriorVectorApproximation.v](theories/InteriorVectorApproximation.v)
assembles those components into Sobolev values and a linear-map-valued
gradient, and retains the actual quadratic errors.
[InteriorLpExhaustion.v](theories/InteriorLpExhaustion.v) uses the
Lebesgue norm of the zero-extended restrictions and Fatou’s lemma to
preserve the bound on the full domain.

[InteriorCorrectedApproximant.v](theories/InteriorCorrectedApproximant.v)
adds the Dirichlet correction and bounds the quadratic errors of both
the values and the gradient. [InteriorQuadraticEstimate.v](theories/InteriorQuadraticEstimate.v)
passes the interior estimate to the original weak solution on a strict
inner ball. It uses quadratic convergence to obtain almost everywhere
convergence of a subsequence and applies Fatou’s lemma.
[InteriorQuadraticHalfBall.v](theories/InteriorQuadraticHalfBall.v)
exhausts the half-ball and proves Menne’s original radius and power.
The result covers the homogeneous equation with quadratic Sobolev
input and finite exponent at least two above the domain dimension,
as used in MK2.

## Lemma 3.6, p. 725

[HessianSlotDifferential.v](theories/HessianSlotDifferential.v)
differentiates the evaluation of the first differential and obtains
the uniform Lipschitz bound required to integrate each Hessian slot
along the segment between the two gradients in the difference equation.
[HessianSegmentIntegral.v](theories/HessianSegmentIntegral.v) proves that
the signed first-differential increment is the integral of the actual
Hessian slot along that segment.
[HessianSymmetricForms.v](theories/HessianSymmetricForms.v) identifies
the operator norm of the actual Hessian and of its symmetric form,
including their differences. [HessianAverageCoefficient.v](theories/HessianAverageCoefficient.v)
constructs the averaged symmetric coefficient on the unit segment.
The average preserves the operator-norm bound on its distance from
the fixed reference form.
[HessianSegmentCoefficientFamily.v](theories/HessianSegmentCoefficientFamily.v)
proves continuity of each averaged slot as the two segment parameters
vary. [HessianSegmentCoefficientAction.v](theories/HessianSegmentCoefficientAction.v)
identifies the signed first-differential increment with the action of
this average on the actual difference quotient.
[ShiftedWeakGradientEquation.v](theories/ShiftedWeakGradientEquation.v)
and [ActualShiftedGradientEquation.v](theories/ActualShiftedGradientEquation.v)
subtract the original and translated tested equations on the smaller ball
for the homogeneous case. The exact coefficient is the integral average
of the actual Hessian. [ShiftedCoefficientMeasurability.v](theories/ShiftedCoefficientMeasurability.v)
gives Borel measurability for its slots.
[BallGradientBorelRepresentative.v](theories/BallGradientBorelRepresentative.v)
selects an almost-everywhere equal Borel gradient with the same finite-exponent norms.
[BorelSobolevGradient.v](theories/BorelSobolevGradient.v) keeps each coordinate
weak derivative and the quadratic moment under this change of representative.
[WeakDifferenceQuotientGradient.v](theories/WeakDifferenceQuotientGradient.v)
derives the quadratic Sobolev membership and the actual weak derivative
of the scalar difference quotient on the common interior domain.

[BallWeakDifferenceQuotient.v](theories/BallWeakDifferenceQuotient.v)
specializes the quotient of the actual weak gradient to the ball of
radius `r-h`. [InteriorClassicalVectorAssembly.v](theories/InteriorClassicalVectorAssembly.v)
keeps the classical gradients of the approximants used in Theorem 3.4.
[SmoothDifferenceQuotientSegment.v](theories/SmoothDifferenceQuotientSegment.v)
uses the fundamental theorem of calculus on each line segment.
[ClassicalQuotientIntegrands.v](theories/ClassicalQuotientIntegrands.v)
supplies the joint and slice measurability needed for integration.
[SmoothDifferenceQuotientLone.v](theories/SmoothDifferenceQuotientLone.v)
integrates the line estimate by Fubini and translation invariance.
[DifferenceQuotientLoneStability.v](theories/DifferenceQuotientLoneStability.v)
controls the change in each fixed quotient through \(L^1\) approximation.
[WeakDifferenceQuotientLone.v](theories/WeakDifferenceQuotientLone.v)
passes the bound to the weak solution on strict inner balls, and
[ExactWeakDifferenceQuotientLone.v](theories/ExactWeakDifferenceQuotientLone.v)
uses [NonnegativeLoneExhaustion.v](theories/NonnegativeLoneExhaustion.v)
to recover the \(L^1\) bound on the full ball of radius `r-h`.

[BorelShiftedHomogeneousCoefficients.v](theories/BorelShiftedHomogeneousCoefficients.v)
uses the Borel representative of the gradient to obtain the original
linearized equation with measurable coefficient slots.
[ShiftedQuotientLpEstimate.v](theories/ShiftedQuotientLpEstimate.v)
applies Theorem 3.4 on the ball of radius `r-h`.
[HalfBallWeakHessianFromQuotients.v](theories/HalfBallWeakHessianFromQuotients.v)
uses the Gilbarg–Trudinger criterion on every compact test carrier in
the original half-ball. [HessianCoordinateQuotientBound.v](theories/HessianCoordinateQuotientBound.v)
passes the bound for the Hilbert length to each coordinate.
[HomogeneousWeakHessianGradientBound.v](theories/HomogeneousWeakHessianGradientBound.v)
obtains the original radius in the preliminary estimate with the
first gradient as the lower-order term.
[ActualHomogeneousWeakHessian.v](theories/ActualHomogeneousWeakHessian.v)
instantiates that estimate with the averaged actual Hessian.

[HomogeneousNonlinearRestriction.v](theories/HomogeneousNonlinearRestriction.v)
restricts the tested equation to interior balls.
[NonnegativeMomentRestriction.v](theories/NonnegativeMomentRestriction.v)
restricts the actual finite first moments with their upper bounds.
[InteriorLpCoverAssembly.v](theories/InteriorLpCoverAssembly.v)
combines bounded quotients on the finite cover of a strict interior
ball. [FixedBallWeakDerivativeFromQuotients.v](theories/FixedBallWeakDerivativeFromQuotients.v)
applies the quotient criterion to the resulting bounds on that ball
and [StrictBallWeakDerivative.v](theories/StrictBallWeakDerivative.v)
uses the same quotient on each member of the cover.
[ActualHomogeneousLocalHessian.v](theories/ActualHomogeneousLocalHessian.v)
obtains the weak second derivatives on every strict interior ball.
[QuadraticFieldHigherIntegrability.v](theories/QuadraticFieldHigherIntegrability.v)
applies Gilbarg and Trudinger Theorem 7.26 to a quadratic coordinate
and its actual weak gradient when the gradient exponent exceeds the dimension.
The coordinate then lies in the same higher exponent on the ball.

[AffineBallWeakData.v](theories/AffineBallWeakData.v) represents the
actual affine function and its constant weak gradient.
[AffineGradientCoordinates.v](theories/AffineGradientCoordinates.v)
subtracts them from the weak solution and its gradient. The gradient
difference quotients are unchanged under this subtraction, so
[ActualHomogeneousAffineGradientBound.v](theories/ActualHomogeneousAffineGradientBound.v)
uses the first gradient of the affine error in the preliminary
half-ball estimate.

[LocalGradientInterpolation.v](theories/LocalGradientInterpolation.v)
uses the local mean Poincaré estimate and a compact test to bound a
first weak gradient coordinate by the (L^p) norm of its weak gradient
and the (L^1) norm of the underlying function. The packing in
[InteriorInterpolationCover.v](theories/InteriorInterpolationCover.v)
and the scale calculation in
[InteriorInterpolationPackedEstimate.v](theories/InteriorInterpolationPackedEstimate.v)
give the interpolation bound in the radius parameter. The coordinate
bounds give the vector estimate in
[InteriorVectorGradientInterpolation.v](theories/InteriorVectorGradientInterpolation.v).
[InteriorAffineAbsorption.v](theories/InteriorAffineAbsorption.v) uses
Simon’s ball absorption to eliminate the first-gradient term. The
homogeneous quadratic-input estimate for the actual integrand and affine
comparison is [ActualHomogeneousAffineHessian.v](theories/ActualHomogeneousAffineHessian.v).
[ExactAffineHessianHalfBall.v](theories/ExactAffineHessianHalfBall.v)
uses uniqueness of the weak derivatives and the exhaustion by strict
inner balls to retain the exact half radius and the factor
(r^{-2-m+m/p}\). The Hessian uses the sum of absolute coordinate entries,
which is equivalent to the Hilbert length by a dimension factor.



## Lemma 3.21, p. 742

[TaylorCutoffTheorem.v](theories/TaylorCutoffTheorem.v) proves the cutoff
lemma for smooth data on a finite-dimensional Hilbert space, with
arbitrary Taylor order. This is the case used by
[MK2 Lemma 7.4](../Kolasinski2026hor/README.md).
[TaylorCutoffProfile.v](theories/TaylorCutoffProfile.v) uses a scalar
cutoff of the squared radial argument. Its open plateaux contain the
closed inner ball and the closed exterior. The scaled derivative
bounds are in [TaylorCutoffProfileBounds.v](theories/TaylorCutoffProfileBounds.v).
[TaylorCutoffFunction.v](theories/TaylorCutoffFunction.v) gives
the displayed construction and its exact local derivative identities.
[TaylorJetDerivativeBounds.v](theories/TaylorJetDerivativeBounds.v)
differentiates the Taylor polynomial and estimates the remainder using
the isometric grouping of the multilinear arguments.
[TaylorCutoffLeibniz.v](theories/TaylorCutoffLeibniz.v) bounds the
product by the binomial sum from the symmetric Leibniz rule.
The input bound is an upper bound on the oscillation on the closed
ball. The theorem chooses the uniform constant on the fixed Hilbert
space before the input function, centre and radius.


From the repository root, run `make Menne2013` to build this library and its dependencies.