# Zygmund (1959)

A. Zygmund, *Trigonometric Series*, second edition, volume I, Cambridge
University Press, 1959. O’Neil (1963), Theorem 2.3, uses the weighted
Hardy inequality in Chapter I, (9.16).

[WeightedHardyPower.v](theories/WeightedHardyPower.v) identifies the two
Hölder factors in the integration-by-parts estimate and normalises the
boundary product. It also proves the cancellation of the output norm
factor in the final scalar inequality.
[WeightedHardyPrimitive.v](theories/WeightedHardyPrimitive.v) applies
Hölder's inequality to the primitive on \((0,x]\) and evaluates the power
integral in the second factor. [WeightedHardyOrigin.v](theories/WeightedHardyOrigin.v)
and [WeightedHardyIncrements.v](theories/WeightedHardyIncrements.v) prove
the two boundary limits of the normalised primitive, using the weighted
Hölder estimate on the corresponding prefix or increment.
[WeightedHardyPrimitiveDerivative.v](theories/WeightedHardyPrimitiveDerivative.v)
gives absolute continuity and the almost-everywhere derivative of the
actual primitive on each initial segment.
[WeightedHardyBoundaryDerivative.v](theories/WeightedHardyBoundaryDerivative.v)
and [WeightedHardyBoundaryAbsoluteContinuity.v](theories/WeightedHardyBoundaryAbsoluteContinuity.v)
give the derivative and absolute continuity of the weighted boundary product.
[WeightedHardyIntegrationByParts.v](theories/WeightedHardyIntegrationByParts.v)
integrates that derivative on a finite positive interval. It uses
Federer's absolute-continuity identity on the retracted interval, with the
same integrands and endpoint values as in (9.16).
[WeightedHardyLocalHolder.v](theories/WeightedHardyLocalHolder.v) applies
Hölder to the second derivative term and gives the weighted inequality
with its lower-end remainder. [WeightedHardyLimit.v](theories/WeightedHardyLimit.v)
passes that inequality to a monotone limit with a vanishing remainder
and recovers the exact constant.
[WeightedHardyExhaustion.v](theories/WeightedHardyExhaustion.v) uses
the intervals \([1/(n+2),n+2]\) and applies monotone convergence on
the positive half-line.
[WeightedHardyActualPrimitive.v](theories/WeightedHardyActualPrimitive.v)
uses the prefix estimate at the origin to remove the remainder and
obtains the sharp bound for the actual primitive from the finite-interval
integral data. Construction of those data from the weighted input alone
uses [WeightedHardyInputRestriction.v](theories/WeightedHardyInputRestriction.v)
to obtain each finite input energy. [WeightedHardyMeasurability.v](theories/WeightedHardyMeasurability.v)
gives measurable power weights on the positive ray, and
[WeightedHardyPrefixes.v](theories/WeightedHardyPrefixes.v) derives the
primitive and its Hölder bound from that input.
[WeightedHardyPrimitiveMeasurable.v](theories/WeightedHardyPrimitiveMeasurable.v)
proves continuity of the primitive on the positive ray.
[WeightedHardyOutputRestriction.v](theories/WeightedHardyOutputRestriction.v)
gives the finite weighted output integrals. [WeightedHardyInequality.v](theories/WeightedHardyInequality.v)
combines these results to prove the weighted inequality (9.16) for the
actual primitive of a nonnegative measurable input.
