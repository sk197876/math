(** Federer (1969), 4.5.15, p. 511. The last radial integral is
    evaluated by positive segments and increasing convergence. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra
  num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import RealMetricBackground RealNormUP NormMetric NormClassOneUP
  NormClassZeroTopology ScalarNormExtendedEmbedding ScalarApproximateTargetTopology
  NormDifferentialUP NormDifferentialLocal
  NormHigherCurveDerivativeUP NormedCurveFundamentalTheorem NormedStieltjesUP
  NormedStieltjesLocal NormedStieltjesUnique NormedStieltjesLaws StieltjesSubstitution
  SegmentRetractionTopology StieltjesIntegral StieltjesMonotone CurveVariationUP CurveArcLength
  LebesgueContinuousDegenerateIntegral LebesgueScalarMeasure MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralGraphEquivalence PartialFunctionUP PartialZeroExtension SummableRealFunctionUP
  ExtendedRealOrderTopology ExtendedRealOrderLimit RealErrorOrderLimit RealScalarOrderLimits
  RealIncreasingIntegralLimit RealSubsetIntegralGraph HausdorffFibreCutoffs
  RealPower RealPowerContinuity RealPowerNaturalHausdorff RealExponentialUP
  RealExponentialSealed RealExponentialLaws SubgraphCriticalLogProfile SubgraphCriticalLogPrimitive.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalLogIntegral.
Variable R : realType.
Local Notation log := (@RealExponential.logarithm R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation k := (@subgraph_critical_log_radius R).
Local Notation F := (@subgraph_critical_log_primitive R).
Local Notation D := (@subgraph_critical_log_majorant_core R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation A := [set r : R^o | (0 < r < 1)%R].
Local Notation M := (real_norm_metric_space hAbs).
Local Notation E := (real_line_metric R).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hm := (lebesgue_scalar_is_measure R).

Local Lemma critical_log_primitive_segment j (a b : R) :
  0 < a -> a <= b -> b < 1 ->
  is_measure_subset_integral mu `[a,b] (real_total_integrand (D j))
    (F j b - F j a)%:E.
Proof.
move=> ha hab hb.
have hC := @subgraph_critical_log_majorant_class_zero R j.
have hAB x : a <= x <= b -> A x.
  move=> /andP [hl hu]; apply/andP; split.
  - exact: lt_le_trans ha hl.
  - exact: le_lt_trans hu hb.
have hD x : A x -> has_norm_differential abs abs A (F j) x
    (@scalar_coefficient_linear_map R R^o (D j x)).
  exact: subgraph_critical_log_primitive_differential.
(* Federer 3.1.11, pp. 220–221, integration of a continuous derivative. *)
have hFTC := @normed_curve_fundamental_theorem R R^o abs hAbs A
  (F j) (D j) a b hab hAB hD hC.
pose q (x : R) := D j (segment_retraction a b x).
have hq : continuous (q : E -> E).
  move=> x U hU.
  have hOn := hAB _ (segment_retraction_bounds x hab).
  have hAt := @norm_class_zero_continuous_at R R^o R^o abs abs hAbs hAbs A
    (D j) (segment_retraction a b x) hC hOn.
  have hCont : (fun t : E => (D j t : E)) @ (segment_retraction a b x : E) -->
      (D j (segment_retraction a b x) : E).
    apply: continuous_comp (@real_scalar_norm_identity_continuous R _) _.
    exact: (continuous_comp hAt (@scalar_norm_real_identity_continuous R _)).
  exact: ((@segment_retraction_continuous R a b x) _ (hCont U hU)).
have hEq x : a <= x <= b -> D j x = q x.
  by move=> hx; rewrite /q segment_retraction_id.
have hFTCq := normed_stieltjes_integral_segment_agreement hEq hFTC.
have hId : curve_locally_finite_variation ((fun x : R => x) : R -> E).
  apply: monotone_locally_finite_variation; by move=> x y hxy.
have hRS := normed_stieltjes_scalar_agreement hId hq hab.
have hValue := normed_stieltjes_integral_unique hAbs hFTCq hRS.
have hLeb := lebesgue_continuous_segment_integral_including_diagonal hq hab.
rewrite -hValue in hLeb.
apply: (measure_integral_graph_equivalent _ hLeb)=> x z.
rewrite !partial_function_zero_extension_graph !real_total_integrand_graph.
have hOn : x \in `[a,b] -> q x = D j x.
  rewrite in_itv /= => hx; symmetry; exact: hEq.
split.
- move=> [[hx hz]|[hx hz]].
  + left; split=> //; by rewrite -(hOn hx).
  + right; by split.
- move=> [[hx hz]|[hx hz]].
  + left; split=> //; by rewrite (hOn hx).
  + right; by split.
Qed.

(** Source for [subgraph_critical_log_majorant]: the rightmost
    integrand in Federer 4.5.15, p. 511. Both the measure at zero
    and the values outside the displayed radial interval are excluded. *)
Definition subgraph_critical_log_majorant j (r : R) : R :=
  if 0 < r <= k then D j r else 0.

Local Lemma critical_log_endpoint_primitive j :
  extended_order_limit (fun i => (F j (k*(i.+1%:R)^-1))%:E) 0%E.
Proof.
apply: real_error_extended_order_limit=> epsilon he.
have [hk hk1] := andP (@subgraph_critical_log_radius_range R).
pose t := Num.min 1 epsilon.
have ht : 0 < t by rewrite /t lt_min ltr01.
have ht1 : t <= 1 by rewrite /t ge_min lexx.
have hte : t <= epsilon by rewrite /t ge_min lexx orbT.
pose d := exp (-t^-1).
have hd : 0 < d := real_exponential_positive laws _.
have [i hi] := @uniform_mesh_small R 0 k d (ltW hk) hd.
exists i=> n hn.
pose r := k*(n.+1%:R)^-1.
have hr : 0 < r by rewrite /r mulr_gt0 // invr_gt0 ltr0n.
have hrd : r < d by have h := hi n hn; rewrite subr0 in h.
have hlog : t^-1 < -log r.
  rewrite ltrNr -[(-t^-1)](real_logarithm_exponential laws) ltNge
    (real_logarithm_order hd hr) -ltNge.
  exact hrd.
have hlogp : 0 < -log r by apply: lt_trans hlog; rewrite invr_gt0.
pose v := (-log r)^-1.
have hv : 0 < v by rewrite /v invr_gt0.
have hvt : v < t.
  rewrite -[t]invrK /v ltf_pV2 ?posrE ?invr_gt0 //.
have hv1 : v <= 1 := le_trans (ltW hvt) ht1.
have hPow : v^+j <= 1.
  by have h := lerXn2r j (ltW hv) ler01 hv1; rewrite expr1n in h.
have hInv : (j.+1%:R : R)^-1 <= 1.
  have h := @fibre_reciprocal_cutoff_antitone R 0 j (leq0n j).
  by rewrite /= invr1 in h.
have hVal : F j r = (j.+1%:R)^-1*(v*v^+j).
  rewrite /subgraph_critical_log_primitive real_power_negative_exponent //.
  by rewrite (@real_power_natural_exponent R (-log r) j.+1 (ltW hlogp)) -exprVn -/v exprS.
have hVal0 : 0 <= F j r.
  have hj0 : 0 <= (j.+1%:R : R)^-1 by rewrite invr_ge0 ler0n.
  rewrite hVal; exact: (mulr_ge0 hj0 (mulr_ge0 (ltW hv) (exprn_ge0 j (ltW hv)))).
rewrite subr0 (ger0_norm hVal0) hVal.
have hFirst : (j.+1%:R)^-1*(v*v^+j) <= 1*(v*v^+j).
  exact: (ler_wpM2r (mulr_ge0 (ltW hv) (exprn_ge0 j (ltW hv))) hInv).
rewrite mul1r in hFirst.
have hSecond : v*v^+j <= v*1 := ler_wpM2l (ltW hv) hPow.
rewrite mulr1 in hSecond.
exact: (le_lt_trans (le_trans hFirst hSecond) (lt_le_trans hvt hte)).
Qed.

(** Source for [subgraph_critical_log_majorant_integral]: the final
    equality at the right margin in Federer 4.5.15, p. 511.
    Use positive closed segments and 2.4.7, p. 84, at zero. *)
Theorem subgraph_critical_log_majorant_integral j :
  is_measure_integral mu (real_total_integrand (subgraph_critical_log_majorant j))
    (F j k)%:E.
Proof.
have [hk hk1] := andP (@subgraph_critical_log_radius_range R).
pose a i := k*(i.+1%:R)^-1.
pose g i r := if a i <= r <= k then D j r else 0.
pose w i := F j k-F j (a i).
have ha i : 0 < a i by rewrite /a mulr_gt0 // invr_gt0 ltr0n.
have hak i : a i <= k.
  have h := @fibre_reciprocal_cutoff_antitone R 0 i (leq0n i).
  rewrite /= invr1 in h.
  by have h' := ler_wpM2l (ltW hk) h; rewrite mulr1 in h'.
have hD0 r : 0 < r -> r <= k -> 0 <= D j r.
  move=> hr hrk.
  have hr1 := le_lt_trans hrk hk1.
  have hp : 0 < -log r.
    by rewrite oppr_gt0 -(@real_logarithm_one R) ltNge
      (real_logarithm_order ltr01 hr) -ltNge.
  by rewrite /subgraph_critical_log_majorant_core mulr_ge0
    ?invr_ge0 ?(ltW hr) // exprn_ge0 ?invr_ge0 ?ltW.
have hnon i r : 0 <= g i r.
  rewrite /g; case: ifP=> // /andP [hl hu].
  exact: (hD0 r (lt_le_trans (ha i) hl) hu).
have hinc i r : g i r <= g i.+1 r.
  have h := @fibre_reciprocal_cutoff_antitone R i i.+1 (leqnSn i).
  have hcut := ler_wpM2l (ltW hk) h.
  rewrite /g; case: ifP=> [/andP [hl hu]|_].
  - by rewrite (le_trans hcut hl) hu.
  - exact: hnon.
have hpoint r : extended_order_limit (fun i => (g i r)%:E)
    (subgraph_critical_log_majorant j r)%:E.
  suff [N hN] : exists N : nat, forall i, (N <= i)%N ->
      g i r = subgraph_critical_log_majorant j r.
    split=> b hb; exists N=> i hi; by rewrite hN.
  rewrite /subgraph_critical_log_majorant; case hBand : (0<r<=k).
  - have [hr hrk] := andP hBand.
    have [N hN] := @uniform_mesh_small R 0 k r (ltW hk) hr.
    exists N=> i hi; have h := hN i hi; rewrite subr0 in h.
    by rewrite /g (ltW h) hrk.
  - exists 0%N=> i _; rewrite /g.
    case: ifP=> // /andP [hl hu].
    by rewrite (lt_le_trans (ha i) hl) hu in hBand.
have hi i : is_measure_integral mu (real_total_integrand (g i)) (w i)%:E.
  have hI := critical_log_primitive_segment j (ha i) (hak i) hk1.
  apply: ((@real_subset_integral_total R R mu `[a i,k] (D j) (g i) (w i)%:E _ _).1 hI).
  - move=> r; rewrite /= in_itv /= => hr; by rewrite /g hr.
  - move=> r hr; have hn : ~~ (a i<=r<=k).
      by apply/negP=> h; apply: hr; rewrite /= in_itv /=.
    by rewrite /g (negPf hn).
have hLimit := @real_affine_order_limit R (fun i => F j (a i)) 0 (-1) (F j k)
  (critical_log_endpoint_primitive j).
rewrite mulr0 addr0 in hLimit.
have eLimit : (fun i => (F j k + -1*F j (a i))%:E) = (fun i => (w i)%:E).
  by apply: funext=> i; rewrite /w mulN1r.
rewrite eLimit in hLimit.
exact: (@real_nonnegative_increasing_integral_limit R R mu hm g
  (subgraph_critical_log_majorant j) (fun i => (w i)%:E) (F j k)%:E
  hnon hinc hpoint hi hLimit).
Qed.
End SubgraphCriticalLogIntegral.
