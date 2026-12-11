(** Giusti (2003), Lemma 8.1, p. 264. Interchanging the line
    average and the spatial integral preserves the integral on
    Euclidean space, by translation invariance. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  EuclideanNormClosedBalls MetricClosedBalls ProjectedThickeningBounds HilbertFormCompactness
  NormMetric RealNormUP NormClassOneUP NormClassZeroArithmetic NormDifferentialUP NormOpenDomainLaws
  ScalarNormalizationRegularity MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP SegmentAverage SegmentAverageFubini.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SegmentMeanTranslation.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation hNX := (inner_norm_real_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space hNX).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Theorem giusti_8_1_integrated_segment_mean (K : set NT) (g : X -> R) (h : X) a :
  compact K -> norm_class_zero NX NS setT g ->
  (forall x, ~ K x -> g x = 0) -> Int g a ->
  Int (fun x => segment_average (fun t => g (x+t*:h))) a.
Proof.
move=> hK hg hSupport hA.
have hKE := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hK.
change (@compact E ((fun x : X => x) @` K)) in hKE.
rewrite image_id in hKE.
have [M [hM hBound]] := @euclidean_compact_inner_norm_bound R m K hKE.
pose C := metric_closed_ball (0 : NT) (M+NX h).
have hC := @euclidean_norm_closed_ball_compact R m 0 (M+NX h).
have hKC x t : K x -> 0 <= t <= 1 -> C (x+t*:(-h)).
  move=> hx /andP [ht0 ht1].
  rewrite /C euclidean_norm_closed_ballE /= subr0.
  apply: le_trans (real_seminorm_triangle hNX.1 _ _) _.
  apply: lerD (hBound x hx) _.
  rewrite inner_normZ (ger0_norm ht0) (real_seminorm_negate hNX.1).
  have hMul := ler_wpM2r (inner_norm_nonnegative hX h) ht1.
  by rewrite mul1r in hMul.
have hOne := @norm_class_zero_constant R X R^o NX NS hNS setT (1:R)
  (fun x _ => @norm_full_domain_interior R X NX x).
have [b [hL hR]] := @segment_average_fubini R m K C setT g (fun _ => 1) (-h)
  hK hC (fun _ _ => Logic.I) hg hSupport hOne hKC.
have eR : (fun x : X => g x*segment_average (fun _ => 1)) = g.
  by apply: funext=> x; rewrite segment_average_const mulr1.
rewrite eR in hR.
have eA := EFin_inj (measure_integral_unique hR hA).
have eL : (fun x : X => 1*segment_average (fun t => g (x-t*:(-h)))) =
    fun x => segment_average (fun t => g (x+t*:h)).
  apply: funext=> x; rewrite mul1r.
  congr segment_average; by apply: funext=> t; rewrite scalerN opprK.
by rewrite eL eA in hL.
Qed.
End SegmentMeanTranslation.
