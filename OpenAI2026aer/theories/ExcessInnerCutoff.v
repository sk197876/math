(** OpenAI (2026), Lemma 5.2 and Lemma 6.2.
    A cut-off that equals one on the whole inner ball. *)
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
  SmoothHalfline ChartTransition RadiusSquare BundleCut GaussianProbes.

From OpenAI2026aer Require Import ChartCutoff ContactPlacement ContactWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessInnerCutoff.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hA).
Local Notation Y := [the metricType R of X].
Local Notation l := ((16:R)*1).
Local Notation d := (@aer_contact_displacement R m 0 1).
Local Notation z0 := (@aer_contact_midpoint R m l).
Local Notation ball := (@metric_closed_ball R Y).
Local Notation patch := (ball 0 (4*1)%R).

(** Source for [aer_excess_inner_cutoff]: blueprint eq:ex:bank and
    eq:pk:cube-range.
    The twofold ball about the contact centre lies inside
    the original patch. The derivative estimate is uniform
    in the choice of centre. *)
Theorem aer_excess_inner_cutoff :
    exists D : R, 0 < D /\
    forall x K, mdist z0 x <= 1 -> patch `<=` K ->
      let y := x-d in
      mdist (0 : X) y <= 1 /\
      exists f eta df, [ /\ aer_chart_cutoff y K 1 f eta df,
        forall z, mdist y z <= 1 -> f z = 1,
        forall z, mdist (0 : X) z <= 2 -> f z = 1,
        forall z, ~ patch z -> f z = 0 /\ eta z = 0 &
        forall z, eta z <= D ].
Proof.
have [D [dp cut]] := @aer_chart_cutoff_uniform R m.
exists D; split=> // x K near inside y.
have ny : mdist (0 : X) y <= 1.
  by rewrite /y /d /aer_contact_displacement subr0 -[0](subrr z0)
    aer_contact_shift_distance.
split=> //.
have [f [eta [df [_ test on off le]]]] := cut 0 2 1 (ler0n R 2) ltr01.
have within z (h : mdist y z <= 1) : mdist (0 : X) z <= 2.
  by have := metric_triangle (0 : X) y z; lra.
have low z (out : ~ patch z) : f z = 0 /\ eta z = 0.
  apply: (off z).
  have high : 4*1 < mdist (0 : X) z by rewrite ltNge; apply/negP=> h; exact (out h).
  lra.
exists f,eta,df; split.
- constructor.
  + exact (aer_cutoff_regular test).
  + exact (aer_cutoff_envelope test).
  + exact (aer_cutoff_values test).
  + exact (aer_cutoff_positive test).
  + exact (aer_cutoff_differential test).
  + by move=> z h; exact (on z (within z (ltW h))).
  by move=> z out; apply: low=> pz; apply: out; exact (inside _ pz).
- by move=> z near0; exact (on z (within z near0)).1.
- by move=> z near0; exact (on z near0).1.
- exact low.
by move=> z; have := le z; rewrite divr1.
Qed.
End ExcessInnerCutoff.
