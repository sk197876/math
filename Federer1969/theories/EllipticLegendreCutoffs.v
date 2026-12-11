(** Federer (1969), 5.2.3, p. 534: continuous cutoffs for
    the Fourier argument for the converse of the Legendre
    necessity. A cutoff equal to one on a ball and vanishing
    outside a larger ball, from the smooth cutoff of 5.2.3,
    p. 536, has a positive integral, and its products with
    cosine sums are summable. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerProductUP InnerNorm InnerNormInequalities
  InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity NormRegularityBilinear NormClassZeroTopology MetricClosedBalls
  CompactSupportFunctionUP SmoothCompactSet EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext MeasureUP MeasureIntegralUP
  SummableRealFunctionUP NormCompactScalarSummability
  RealTotalCharacteristicBounds
  EllipticRadiusCutoff EllipticLegendreCosineSums EllipticLegendreConcentration.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Cutoffs.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NR := (fun t : R^o => `|t|).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).

(** Source for [legendre_cutoff]: a continuous cutoff psi
    with 0 <= psi <= 1, psi = 1 on the closed ball of radius
    r and psi = 0 outside the open ball of radius rho; its
    integral is positive and its products with cosine sums
    are summable. From the cutoff of Federer 5.2.3, p. 536,
    for the Fourier argument behind 5.2.3, p. 534. *)
Lemma legendre_cutoff (r rho : R) : 0 < r -> r < rho ->
  exists psi : X -> R, [/\ forall t, 0 <= psi t <= 1,
    forall t, NX t <= r -> psi t = 1,
    forall t, psi t <> 0 -> NX t < rho,
    exists Psi : R, 0 < Psi /\
      is_measure_integral mu
        (real_total_integrand (fun t : T => psi t)) Psi%:E &
    forall s : seq (R * X), exists iota : R,
      is_measure_integral mu (real_total_integrand
        (fun t : T => legendre_cosine_sum s t * psi t)) iota%:E].
Proof.
move=> hr hrho.
have ht : 0 < (rho - r) / 2 by rewrite divr_gt0 // subr_gt0.
have htr : (rho - r) / 2 < rho - r by rewrite ltr_pdivrMr //; lra.
have [psi [L [hSmooth [hB [hOne [hSupp [hSuppIn _]]]]]]] :=
  @elliptic_radius_cutoff_exists R m 0 r rho ((rho - r) / 2) hr ht htr.
have hOne' t : NX t <= r -> psi t = 1.
  by move=> h; apply: hOne; rewrite subr0.
have hIn t : psi t <> 0 -> NX t < rho.
  move=> h.
  have := hSuppIn t (@subset_closure NT [set x : NT | psi x <> 0] t h).
  by rewrite /= subr0.
have hC0 : norm_class_zero NX NR setT psi :=
  (@norm_class_zeroP R X R^o NX NR GX GR setT psi).1 (hSmooth 0%N).
pose K := @Build_smooth_compact_set R X NX GX (fun _ => True)
  (@real_function_support R NT psi) (fun _ _ => Logic.I) hSupp.
have hOff (f : X -> R) : (forall y, psi y = 0 -> f y = 0) ->
    forall x, ~ smooth_compact_carrier K x -> f x = 0.
  by move=> hf x hx; apply: hf; exact: real_function_zero_off_support hx.
pose hm := euclidean_lebesgue_is_measure R m.
have hSum := @norm_compact_scalar_summable R X NX GX mu hm
  (@euclidean_distribution_measure_borel R m)
  (@euclidean_distribution_measure_compact_finite R m) K.
exists psi; split=> //.
- have [Psi hPsi] := hSum psi hC0 (hOff psi (fun y h => h)).
  exists Psi; split=> //.
  have [d [hd hNear]] := @norm_class_zero_local_control R X R^o NX NR GX
    setT psi 0 (1 / 2) hC0 Logic.I ltac:(by rewrite divr_gt0 ?ltr01 ?ltr0n).
  pose J := [set x : NT | mdist (0 : NT) x < d].
  have hJ : @open NT J := @metric_open_ball_open R NT 0 d.
  have h0J : J 0 by rewrite /J /= mdistxx.
  have hPos := @euclidean_distribution_measure_open_positive R m J 0 hJ h0J.
  have hMeas := @euclidean_distribution_measure_open R m J hJ.
  have hHalf : (0 < 1 / 2 :> R) by rewrite divr_gt0 // ?ltr01 ?ltr0n.
  have hLower := @real_total_integral_level_lower_bound R T mu hm J
    (fun x => psi x) Psi%:E (1 / 2) hMeas hHalf hPsi
    (fun x => proj1 (andP (hB x))).
  have hOn (x : T) : J x -> 1 / 2 <= psi x.
    move=> hx.
    have hx' : NX (x - 0) < d.
      change (is_true (NX (0 - x) < d)) in hx.
      by rewrite subr0 -(inner_normN hX) -sub0r.
    have h := (hNear x hx').2.
    have h0 : psi 0 = 1 by apply: hOne'; rewrite inner_norm0 ltW.
    change (is_true (`|psi x - psi 0| < 1 / 2)) in h.
    move: h; rewrite h0 ltr_norml => /andP [h1 h2]; lra.
  have hv := hLower hOn.
  have hE : (0 < (1 / 2 : R)%:E)%E by rewrite lte_fin.
  have hPosM := mule_gt0 hE hPos.
  by have := lt_le_trans hPosM hv; rewrite lte_fin.
- move=> s.
  have hk := legendre_cosine_sum_class s.
  have hProd := @norm_class_scalar_product R X R^o NX NR GX GR (fun _ => True)
    psi (legendre_cosine_sum s) 0 (hSmooth 0%N) hk.
  have hProd0 :=
    (@norm_class_zeroP R X R^o NX NR GX GR (fun _ => True) _).1 hProd.
  have hz : forall y, psi y = 0 -> psi y *: (legendre_cosine_sum s y : R^o) = 0.
    by move=> y h; rewrite h scale0r.
  have [a ha] := hSum _ hProd0 (hOff _ hz).
  exists a.
  have -> : (fun t : T => legendre_cosine_sum s t * psi t) =
      (fun t : T => psi t *: (legendre_cosine_sum s t : R^o)).
    by apply: funext=> t; rewrite mulrC.
  exact: ha.
Qed.
End Cutoffs.
