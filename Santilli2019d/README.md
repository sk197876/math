# Santilli (2019)

M. Santilli, “Rectifiability and approximate differentiability of higher
order for sets.” This subproject supplies prerequisites of Hor Section 10.

- [ApproximateFunctionDifferentiability.v](theories/ApproximateFunctionDifferentiability.v)
  gives Definition 2.3 using the Taylor-error superlevel sets on the
  domain with the centre removed.
- [ApproximateValueMeasurability.v](theories/ApproximateValueMeasurability.v)
  supplies the measurability step of the proof of 2.11. Translate the
  centred Euclidean density to Federer's covering relation and apply
  the measurability criterion of Federer 2.9.11 to open preimages.
- [ApproximateSmoothCharts.v](theories/ApproximateSmoothCharts.v)
  gives measurable agreement sets and assembles measurable functions
  from countably many almost-everywhere agreements.
- [ApproximateOrderOne.v](theories/ApproximateOrderOne.v)
  proves the order-zero case of 2.11 with exponent one. Obtain
  finite approximate growth from the order-zero Taylor polynomial.
  Then apply Federer 3.1.16 with a sequence of positive tolerances
  tending to zero to give countably many (C^1) agreement charts.
- [SmoothTaylorRecognition.v](theories/SmoothTaylorRecognition.v) uses
  Federer's compact Taylor remainder at one point of an open domain.
  The local form supplies the actual coefficients of smooth functions
  defined on coordinate charts, as used in Hor 10.11. The whole-space
  form gives the recognition result used in Santilli 2.10.
- [ApproximateTaylorTruncation.v](theories/ApproximateTaylorTruncation.v)
  proves the order reduction used in 2.12 for integer-order
  approximate differentiability. Removing the highest homogeneous term
  gives the lower-degree approximation with exponent one.
- [ApproximateLinearDifferentiability.v](theories/ApproximateLinearDifferentiability.v)
  proves 2.11 in positive base and target dimensions. Use the induction
  hypothesis and Taylor recognition on the previous order's agreement
  charts to obtain measurable coordinates at the next order. The
  resulting linear remainder jet supplies countably many charts by
  [Isakov's approximation theorem](../Isakov1987/theories/LinearRemainderApproximation.v).
  The uniqueness step uses Isakov's finite coefficient estimate in place
  of the first nonzero homogeneous term on a cone.
- [IntegerApproximation.v](theories/IntegerApproximation.v) gives the
  compact-set value approximation from 2.12 for integer orders and a
  finite-measure domain. Truncate the polynomial, use 2.11 to make the
  original jet measurable, and apply Isakov's Theorem 1 to that jet.
  This is the conclusion used in Hor 10.10.
- [ChosenIntegerJet.v](theories/ChosenIntegerJet.v) proves that the
  chosen integer Taylor coefficients are measurable and that their
  lower derivatives agree across orders wherever the approximate
  polynomials are defined. The proof uses the coefficient identity
  for truncation and the uniqueness in 2.4.
- [ApproximateSetDifferentiability.v](theories/ApproximateSetDifferentiability.v)
  gives the cylinder mass and polynomial graph conditions of Definition
  3.8. It also derives the positive lower density at the centre used
  in 3.14.
- [DyadicDensityThreshold.v](theories/DyadicDensityThreshold.v) proves
  the annulus estimate used in the proof of 3.6. It changes the threshold
  from a power of the ball radius to the same power of the point's
  distance from the centre.
- [ApproximateTangentPlane.v](theories/ApproximateTangentPlane.v)
  obtains the tangent directions from the cylinder bounds in 3.14.
  [ApproximateTangentTranslation.v](theories/ApproximateTangentTranslation.v)
  transports the directions and lower density back to the original centre.
- [ApproximateTangentOuter.v](theories/ApproximateTangentOuter.v)
  gives the other inclusion using the normal-height criterion of 3.6.
  [ApproximateModelNormalTails.v](theories/ApproximateModelNormalTails.v)
  controls the normal height by the distance to the polynomial graph and
  its first-order remainder.
  [ApproximateModelTangent.v](theories/ApproximateModelTangent.v)
  combines the inclusions to identify the approximate tangent in 3.14.
- [ApproximatePlaneModel.v](theories/ApproximatePlaneModel.v) proves
  the sufficiency in Remark 3.16. Use the zero polynomial over the
  plane, the cylinder lower bound, and the normal-height tail estimate
  to verify the two conditions of Definition 3.8.
- [ApproximateChartDirectional.v](theories/ApproximateChartDirectional.v)
  supplies lower directional mass bounds for the plane criterion.
  Full density controls the missing mass in a shifted source ball.
  Differentiability places its image near the scaled tangent direction,
  and the inverse Lipschitz bound controls the image mass from below.
- [ApproximateRectifiableChart.v](theories/ApproximateRectifiableChart.v)
  retains a full-density chart at almost every point of a finite
  measurable rectifiable set. The image of its differential gives the
  tangent of the chart measure. The chart also supplies directional
  lower mass after centring.
- [ApproximateTangentNormalTails.v](theories/ApproximateTangentNormalTails.v)
  uses Federer 3.2.16 to control the normal tails of the Hausdorff measure.
  [ApproximateFirstModelFromTangent.v](theories/ApproximateFirstModelFromTangent.v)
  combines this estimate with the directional lower mass and Remark 3.10
  to obtain the order-one candidate of Remark 3.16.
- [ApproximateSetOffSet.v](theories/ApproximateSetOffSet.v) proves the
  exterior null-set conclusion of 5.6 for a finite measurable set, using
  the positive lower density of 3.14 and Federer 2.10.19(4).

- [ChosenHolderJet.v](theories/ChosenHolderJet.v) uses the polynomial
  uniqueness and coefficient measurability for the integer order to
  select the coefficients of a prescribed class-\((k,\alpha)\) model.
  [CountableHolderAgreement.v](theories/CountableHolderAgreement.v) proves
  the finite-measure function-agreement case of Theorem 2.12 for
  \(0<\alpha<1\). It applies Isakov's extension with tolerances tending
  to zero and preserves the same exponent in every representative.
  [DyadicDensityRealPower.v](theories/DyadicDensityRealPower.v) gives
  the real-power annulus estimate used to pass from set models to
  function models in the application to Hor 10.8.

From the repository root, run `make Santilli2019d` to build this library and its dependencies.