(** OpenAI (2026), Proposition 4.3. Choice of a common
    spatial cut-off at the point of contact. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP
  NormHigherCurveDerivativeUP NormDifferentialLinear NormDifferentialLocal
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialArithmetic ContinuousMultilinearUP ContinuousMultilinearSealed
  ScalarUnitCutoffUP ScalarUnitCutoffSealed ScalarUnitCutoffSmooth
  ScalarClassZeroMeasurable RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurvePolynomialDerivatives RealCurveDerivativeAlgebra RealMetricBackground
  NormMetric NormMetricScaleContinuity RealOpenIntervals NormDifferentialLocalMaximum
  ScalarCoefficients TensorUP ProductInnerDifferential NormBilinearDifferentialAlgebra
  InnerMetric InnerNorm InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  NormDifferentialBilinearProduct NormDifferentialSubtraction
  NormDifferentialFiniteCalculus NormRegularityBilinear NormBoundedBilinearUP
  NormDifferentialScalarProduct NormBoundedLinearTopology MetricClosedBalls
  CoveringFamilyUP EuclideanClosedBallCompact InnerCauchy TraceDefinition TraceCyclic
  HomInnerCoordinates HomInnerTrace OrthonormalFamilies FiniteCoordinates
  EuclideanHomOperator HomSpaceTopology HomNormBound.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile AllardImageVarifoldMaps
  AllardHomInnerProduct AllardOrthogonalProjectors.
From OpenAI2026aer Require Import InwardCalculus MeanCutoff GaussianKernel
  GaussianDifferentiation GaussianField GaussianTrace GaussianCutoff ScalarOrder
  SmoothHalfline ChartTransition RadiusSquare BundleCut GaussianProbes ChartCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section SeparationCutoff.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation ON := (@euclidean_operator_norm R m m).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation line := (real_line_metric R).
Local Notation GA := (scalar_absolute_value_norm R).

Local Notation closed := (@metric_closed_ball R X).

(** Source for [aer_separation_cutoff]: blueprint
    eq:ct:nearhit-scalar and eq:ct:nearhit-bank. The two
    support statements allow the same test on the parent
    ball and on the entire parameter patch. *)
Theorem aer_separation_cutoff :
  exists D : R, 0 < D /\
  forall (x y : X) (r : R), 0 < r -> mdist x y <= r ->
  exists f eta df,
    [ /\ aer_chart_cutoff y (closed x (4*r)) r f eta df,
      forall K, closed x (4*r) `<=` K -> aer_chart_cutoff y K r f eta df,
      forall z, mdist y z <= r -> f z = 1 &
      forall z, eta z <= D/r ].
Proof.
have [D [dp cutoff]] := @aer_chart_cutoff_uniform R m.
exists D; split=> // x y r rp near.
have [f [eta [df [_ cut inner off size]]]] := cutoff y r r (ltW rp) rp.
have sub : closed y (r+r) `<=` closed x (4*r).
  move=> z dist; apply: (le_trans (metric_triangle x y z)).
  by apply: (le_trans (lerD near dist)); lra.
have extend K (inside : closed x (4*r) `<=` K) : aer_chart_cutoff y K r f eta df.
  have [cls reg values pos diff enter leave] := cut.
  constructor=> // z nz; apply: leave=> hz; exact (nz (inside z (sub z hz))).
have base : aer_chart_cutoff y (closed x (4*r)) r f eta df.
  by apply: extend=> z hz.
exists f,eta,df; split=> //.
by move=> z hz; exact (inner z hz).1.
Qed.
End SeparationCutoff.
