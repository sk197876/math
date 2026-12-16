# O’Neil (1963)

R. O’Neil, “Convolution operators and (L(p,q)) spaces”, *Duke Math. J.*
30 (1963), 129–142. Hor 9.22 applies Menne (2012), Lemma 6.3, which
uses the Sobolev estimate of Lemma 6.1. In the subcritical case Menne
uses the method of Gilbarg–Trudinger, Lemma 7.16, and cites O’Neil as a
source for the convolution estimate. The formalisation uses O’Neil’s
Theorem 2.6 for this step in dimensions above two. Its proof uses
Hardy’s inequality from Lemma 2.3, for which O’Neil refers to
[Zygmund, volume I, (9.16)](../Zygmund1959/README.md).

For Hor 9.22 in dimension two, Menne’s exponent is one. The scalar
endpoint proofs in [Menne2012](../Menne2012/README.md) use the weak
order-one convolution bound and dyadic truncation. Menne’s separate
one-dimensional case of Lemma 6.1 cites Federer 4.5.9(30), 4.5.16,
and 2.9.20.

[DistributionRearrangement.v](theories/DistributionRearrangement.v)
defines the distribution and decreasing rearrangement of a real
function in 1.2. It expresses the decreasing inverse as an extended
supremum and proves its order bounds at the original distribution
levels.

[RearrangedSuperlevels.v](theories/RearrangedSuperlevels.v) bounds each
strict superlevel on the positive half-line between two initial
intervals with the same right endpoint. The lower inclusion uses
continuity of the distribution from the right.
[RearrangedDistribution.v](theories/RearrangedDistribution.v) shows that
these intervals have the same Lebesgue measure, including when the
endpoint is infinite. Thus the rearrangement has the distribution
stated in 1.2.

[RearrangedLeftContinuity.v](theories/RearrangedLeftContinuity.v) gives
the left limit of the chosen inverse at each positive argument.
[RearrangedAverage.v](theories/RearrangedAverage.v) defines the mean on
the initial interval and proves that it dominates the decreasing
rearrangement. [RearrangedAverageLevels.v](theories/RearrangedAverageLevels.v)
computes the interval integral by applying Fubini to its subgraph.
Its expression in terms of the distribution uses the distribution
clipped at the interval length, including at a jump of the inverse.
[RearrangedAverageMonotone.v](theories/RearrangedAverageMonotone.v)
uses that formula to prove that the maximal average is decreasing.

[RearrangedClipping.v](theories/RearrangedClipping.v) gives the
distributions of the capped part and the excess in Lemma 1.4.
[DistributionLayerIntegral.v](theories/DistributionLayerIntegral.v)
integrates the tail distribution by Fubini, including infinite values.
[ConvolutionWeightedSubstitution.v](theories/ConvolutionWeightedSubstitution.v)
uses Tonelli on the weighted subgraph to perform the substitution in
1.5, equation (1.7), including distribution levels with atoms.
[ConvolutionWeightedTail.v](theories/ConvolutionWeightedTail.v) splits
the clipped rearrangement integral at the rearrangement quantile. The
constant part combines with the mass of the excess, giving the leading
product of maximal averages in 1.5.
[ConvolutionClippedBound.v](theories/ConvolutionClippedBound.v) applies
the clipped layer estimate to the actual section integrals. The
rearrangement of the translated second factor gives a common bound for
all sections and for their maximal rearrangement.
[EuclideanConvolutionReflection.v](theories/EuclideanConvolutionReflection.v)
supplies the distribution equality for the sections of ordinary
Euclidean convolution. [ConvolutionSectionSplit.v](theories/ConvolutionSectionSplit.v)
identifies the convolution as the sum of the capped and excess section
integrals on their common domain of integration.
[ConvolutionHighTruncation.v](theories/ConvolutionHighTruncation.v)
bounds the maximal rearrangement of the convolution with the excess
above the truncation level by its \(L^1\) mass times the maximal
rearrangement of the second factor.
[EuclideanOrderOneKernel.v](theories/EuclideanOrderOneKernel.v) computes
the distribution of the order-one kernel from the volume of the
punctured Euclidean ball. [ConvolutionTruncationWeakBound.v](theories/ConvolutionTruncationWeakBound.v)
gives the weak endpoint bound when the convolution is split into
integrable and uniformly bounded parts with the stated scale estimates.

For Corollary 1.6, [RearrangedAveragesTailIdentity.v](theories/RearrangedAveragesTailIdentity.v)
integrates by parts on the positive tail. [RearrangedTailCorollary.v](theories/RearrangedTailCorollary.v)
identifies the weighted tail with the Lebesgue integral of the product
of the decreasing rearrangements and compares it with the tail involving
the decreasing averages. [EuclideanConvolutionTail.v](theories/EuclideanConvolutionTail.v)
applies that bound to Euclidean convolution using the section integrals
of Lemma 1.5.

[RearrangedPowerIntegral.v](theories/RearrangedPowerIntegral.v) proves
equality of the original and rearranged power integrals used in Lemma 2.2.
[RearrangedAveragePower.v](theories/RearrangedAveragePower.v) applies
Zygmund’s Hardy inequality with weight exponent zero to the actual
primitive of the rearrangement, giving the constant of Lemma 2.2.
[RearrangedAveragePowerTransfer.v](theories/RearrangedAveragePowerTransfer.v)
uses the opposite comparison, between the rearrangement and its average,
to pass a bound for the average back to the original power integral.
[PositiveReciprocalSubstitution.v](theories/PositiveReciprocalSubstitution.v)
performs the reciprocal change of variables from the proof of Theorem 2.6
on a finite positive interval. [OrderOneReciprocalWeights.v](theories/OrderOneReciprocalWeights.v)
identifies the resulting weights for the order-one estimate with output
principal exponent two.
[PositiveReciprocalExhaustion.v](theories/PositiveReciprocalExhaustion.v)
extends the substitution to the positive half-line by monotone
exhaustion. [PositiveReciprocalTail.v](theories/PositiveReciprocalTail.v)
identifies an integral over a tail with the primitive at the reciprocal
endpoint, and [PositivePowerTail.v](theories/PositivePowerTail.v)
evaluates the power integrals used to dominate the tail.
[RearrangedAveragePositiveProfiles.v](theories/RearrangedAveragePositiveProfiles.v)
gives measurability of the decreasing averages and their reciprocal
profiles. [PositiveProfileMeasurability.v](theories/PositiveProfileMeasurability.v)
provides the associated power and weight operations.
[LorentzSecondaryExponent.v](theories/LorentzSecondaryExponent.v)
proves the weak estimate in Lemma 2.4 and the increase of the secondary
exponent in Lemma 2.5 by integrating the decreasing profile.
[OrderOneWeightedInput.v](theories/OrderOneWeightedInput.v) and
[OrderOneWeightedOutput.v](theories/OrderOneWeightedOutput.v) transport
the input and output integrals in the proof of Theorem 2.6 across the
reciprocal substitution.
[OrderOneConvolutionTailFinite.v](theories/OrderOneConvolutionTailFinite.v)
uses the input power integral and the kernel profile to dominate the
product of decreasing averages by a constant times \(t^{-3/2}\).
[OrderOneHardyConvolution.v](theories/OrderOneHardyConvolution.v)
applies Zygmund’s theorem to the actual reciprocal primitive.
Corollary 1.6 then bounds the weighted power integral of the output
profile with the coefficient from the Hardy inequality.
[OrderOneConvolutionFromTail.v](theories/OrderOneConvolutionFromTail.v)
uses the Euclidean kernel profile in that inequality. It applies
Lemma 2.5 and equimeasurability to control the ordinary square integral
of the output.

[EuclideanConvolutionBorel.v](theories/EuclideanConvolutionBorel.v) and
[EuclideanConvolutionMeasuredSections.v](theories/EuclideanConvolutionMeasuredSections.v)
give measurability of the product integrand, its sections, and the
function defined by the finite section integrals.
[EuclideanConvolutionTailSections.v](theories/EuclideanConvolutionTailSections.v)
chooses the quantiles and uses the actual clipped and excess sections
in Corollary 1.6.
[EuclideanOrderOneKernelBorel.v](theories/EuclideanOrderOneKernelBorel.v)
uses Gilbarg–Trudinger’s Borel kernel and introduces the near and far
cutoffs. [EuclideanOrderOneFiniteSections.v](theories/EuclideanOrderOneFiniteSections.v)
uses the two cutoffs to prove that a bounded integrable input gives
an actual finite convolution integral at every centre.
[EuclideanOrderOneStrongConvolution.v](theories/EuclideanOrderOneStrongConvolution.v)
combines these results to prove the order-one case of 2.6 with output
exponent two for bounded nonnegative Borel functions supported on a set
of finite measure. The conclusion gives the actual convolution function
and its finite square integral. [OrderOneSquareIntegralConstant.v](theories/OrderOneSquareIntegralConstant.v)
expresses the upper bound as a dimensional coefficient times the input
power integral raised to (2/p).

From the repository root, run `make ONeil1963` to build this library and its dependencies.