(** Gilbarg and Trudinger (2001), Lemma 7.24, p. 169.
    Every original compact smooth test is an admissible finite-exponent
    Lebesgue test in the weak convergence argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  EuclideanCompactLebesgueData EuclideanDistributionMeasureContext NormDifferentialUP
  NormBoundedLinearTopology NormClassOneUP NormClassZeroTopology NormCompactFunctionBound LocalUniquenessExample
  Distributions SmoothCompactSet RealMetricBackground TopologicalBorel
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostBasic MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages TotalScalarLpUP.
From GT2001 Require Import SobolevClassicalDerivative MollificationUniformLp MollificationLpRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactTestLp.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation RT := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hM := (measure_restrict_is_measure hm U).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).

Theorem gt_7_24_smooth_test_global_lp (theta : DT) (p : R) :
  1 <= p -> total_scalar_lp Leb p%:E (tv theta).
Proof.
move=> hp.
have [C [D [_ [hOff hClass]]]] := @gt_7_22_smooth_test_whole_extension R n U hU theta.
pose K := (smooth_compact_carrier C : set T).
have hKM := @euclidean_smooth_compact_lebesgue_measurable R n setT C.
have hKFin := @euclidean_smooth_compact_lebesgue_finite R n setT C.
have hMass0 := @measure_nonnegative R T Leb hm K.
have hFin : Leb K \is a fin_num by rewrite ge0_fin_numE.
pose m := fine (Leb K).
have em : Leb K=m%:E by rewrite /m fineK.
have hm0 : 0 <= m by move: hMass0; rewrite em lee_fin.
have hZero := norm_class_one_zero hClass.
have [B [hB hBnd]] := @norm_class_zero_compact_bounded R X R^o NX NS GX GS setT K (tv theta)
  (smooth_compact_is_compact C) (fun _ _ => Logic.I) hZero.
have hCont : continuous (fun x : T => (tv theta x : RT)).
  move=> x; exact (continuous_comp (@euclidean_distribution_inner_to_norm R n x)
    (@norm_class_zero_continuous_at R X R^o NX NS GX GS setT (tv theta) x hZero Logic.I)).
have hMeas : is_measure_measurable_function Leb (total_scalar_function (tv theta)).
  constructor.
  - rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hm.
  move=> V hV; rewrite partial_function_total_preimage.
  exact: (@euclidean_borel_measurable R n _ (open_borel_set
    ((@continuousP T RT (fun x => (tv theta x : RT))).1 hCont V hV))).
exact: (@gt_7_1_finite_support_norm_bound R T Leb hm p (tv theta) K m B
  hp hm0 (ltW hB) hKM em hMeas hBnd hOff).1.
Qed.
Corollary gt_7_24_smooth_test_lp (theta : DT) (p : R) :
  1 <= p -> total_scalar_lp mu p%:E (tv theta).
Proof.
move=> hp.
have hOpen : @open XT U.
  rewrite openE=> x hx.
  exact ((@norm_domain_interior_neighbourhood R X NX GX U x).1 (@hU x hx)).
have hUM : measure_measurable Leb (U : set T) := @euclidean_distribution_measure_open R n U hOpen.
exact: (@gt_7_2_restriction_lp_bound R T Leb hm p hp U hUM (tv theta)
  (gt_7_24_smooth_test_global_lp theta hp)).1.
Qed.
End CompactTestLp.
