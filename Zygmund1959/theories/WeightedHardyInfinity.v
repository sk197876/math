(** Zygmund (1959), volume I, Chapter I, (9.16).
    At the upper endpoint, fix an initial part of the prefix
    and apply the weighted Hölder bound to the remaining tail. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal set_interval ring.
From Federer Require Import RealPower RealPowerContinuity ConjugateExponents
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralComparison MeasureSubsetIntegral RealSubsetIntegralGraph
  SummableRealFunctionUP SummableIncreasingCutoffTails TotalScalarCutoff RealTotalCharacteristicBounds
  LebesgueScalarMeasure EuclideanLebesgueBoxes.
From Zygmund1959 Require Import WeightedHardyOrigin.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyInfinity.
Variables (R : realType) (r s : R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation LM := (lebesgue_scalar_is_measure R).
Local Notation q := (finite_conjugate_exponent r).
Local Notation p := (1-s/(r-1)).
Local Notation alpha := (p*q^-1).
Local Notation K := (real_power p^-1 q^-1).
Local Notation size n := (n.+1%:R:R).
Local Notation A n := (`[-size n,size n]%classic : set R).
Variables (F g : R -> R).

Theorem zygmund_I_9_16_normalised_prefix_at_infinity :
  1 < r -> s < r-1 -> is_measure_summable Leb (real_total_integrand g) -> (forall x, 0 <= g x) ->
  (forall a x, 0 < a -> a <= x -> exists e : R, 0 <= e /\
    is_measure_subset_integral Leb (`]a,x]%classic) (real_total_integrand g) e%:E /\
    `|F x-F a| <= real_power e r^-1*real_power (p^-1*real_power x p) q^-1) ->
  forall eps, 0 < eps -> exists a, 0 < a /\ forall x, a <= x -> `|F x|*real_power x (-alpha) <= eps.
Proof.
move=> r1 s_max [total I_g] g0 prefixes eps eps0.
have r0 := lt_trans ltr01 r1.
have r_inv0 : 0 < r^-1 by rewrite invr_gt0.
have p0 : 0 < p.
  have denom0 : 0 < r-1 by rewrite subr_gt0.
  by rewrite subr_gt0 ltr_pdivrMr // mul1r.
have q0 := lt_trans ltr01 (finite_conjugate_exponent_strict r1).
have alpha0 : 0 < alpha by rewrite mulr_gt0 ?invr_gt0.
have K0 := real_power_nonnegative p^-1 q^-1.
have K1 : 0 < K+1 := lt_le_trans ltr01 (ltac:(by rewrite addrC lerDl) : 1 <= K+1).
pose h := eps/2.
have h0 : 0 < h := divr_gt0 eps0 (ltr0n R 2).
pose b := h/(K+1).
have b0 : 0 < b := divr_gt0 h0 K1.
have measured_A n : measure_measurable Leb (A n) := lebesgue_scalar_segment_measurable _ _.
have increasing a b' : (a <= b')%N -> A a `<=` A b'.
  move=> ab x; rewrite !set_itvcc => /andP[lower upper].
  have size_le : size a <= size b' by rewrite ler_nat.
  apply/andP; split; last exact: le_trans upper size_le.
  by apply: le_trans _ lower; rewrite lerN2.
have cover : measure_almost_everywhere Leb [set x | g x=0 \/ exists n, A n x].
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> x _; right.
  exists (Num.bound `|x|).
  have size_x : `|x| <= size (Num.bound `|x|).
    by apply: le_trans (ltW (archi_boundP (normr_ge0 x))) _; rewrite ler_nat leqnSn.
  by rewrite set_itvcc; move: size_x; rewrite ler_norml.
have [tail [tail_values tail_small]] := @summable_increasing_cutoff_tails R R Leb LM g total (fun n => A n)
  g0 I_g measured_A increasing cover.
have [N small] := tail_small (real_power b r) (real_power_strictly_positive r b0).
pose a := size N.
have a0 : 0 < a by rewrite /a ltr0n.
pose d := real_power (1 + `|F a|/h) alpha^-1.
have d_nonneg : 0 <= d := real_power_nonnegative _ _.
have d_power : real_power d alpha = 1 + `|F a|/h.
  exact: real_power_inverse_power (addr_ge0 ler01 (divr_ge0 (normr_ge0 _) (ltW h0))) alpha0.
pose cutoff := a+d+1.
have a_cutoff : a <= cutoff.
  by rewrite /cutoff -addrA lerDl addr_ge0 ?ler01.
have d_cutoff : d <= cutoff.
  by rewrite /cutoff [a+d]addrC -addrA lerDl addr_ge0 ?ler01 ?ltW.
exists cutoff; split; first exact: lt_le_trans a0 a_cutoff.
move=> x large.
have ax := le_trans a_cutoff large.
have x0 := lt_le_trans a0 ax.
have [e [e0 [integral holder]]] := prefixes a x a0 ax.
pose Ix := (`]a,x]%classic : set R).
have e_le : e <= tail N.
  pose rest := total_scalar_cutoff Ix g.
  have exact_rest : is_measure_integral Leb (real_total_integrand rest) e%:E.
    apply: (@real_subset_integral_total R R Leb Ix g rest e%:E _ _).1 integral.
    - exact: total_scalar_cutoff_on.
    exact: total_scalar_cutoff_off.
  rewrite -lee_fin; apply: (@measure_integral_monotone R R Leb LM _ _ _ _ exact_rest (tail_values N)).
  apply: (@real_total_pointwise_order_almost R R Leb LM)=> t.
  case: (pselect (Ix t))=> inside.
  - have greater : a < t by move: inside; rewrite /Ix set_itvoc=> /andP[].
    have outside : (~` A N) t by rewrite /a in greater; rewrite set_itvcc=> /andP[_ at_most]; move: greater; rewrite ltNge at_most.
    by rewrite /rest (total_scalar_cutoff_on g inside) (total_scalar_cutoff_on g outside).
  rewrite /rest (total_scalar_cutoff_off g inside).
  case: (pselect ((~` A N) t))=> outside.
  - by rewrite (total_scalar_cutoff_on g outside); exact: g0.
  by rewrite (total_scalar_cutoff_off g outside).
have e_small := le_lt_trans e_le (small N (leqnn N)).
have root : real_power e r^-1 <= b.
  have estimate := @real_power_monotone R e _ r^-1 e0 (ltW e_small) r_inv0.
  by rewrite (@real_power_root_cancel R b r (ltW b0) r0) in estimate.
have normalized := @zygmund_I_9_16_normalise_prefix R r s x e (F x-F a) r1 s_max x0 e0 holder.
have h_tail : `|F x-F a|*real_power x (-alpha) <= h.
  apply: le_trans normalized (le_trans (ler_wpM2l K0 root) _).
  rewrite /b mulrA ler_pdivrMr // mulrDr mulr1 [h*K]mulrC lerDl.
  exact: ltW h0.
have h_initial : `|F a|*real_power x (-alpha) <= h.
  rewrite real_power_negative_exponent // ler_pdivrMr ?real_power_strictly_positive //.
  have bound := @real_power_monotone R d x alpha d_nonneg (le_trans d_cutoff large) alpha0.
  rewrite d_power in bound.
  have scaled := ler_wpM2l (ltW h0) bound.
  rewrite mulrDr mulr1 mulrCA (mulfV (lt0r_neq0 h0)) mulr1 in scaled.
  apply: le_trans _ scaled.
  by rewrite addrC lerDl; exact: ltW h0.
have triangle : `|F x| <= `|F a| + `|F x-F a|.
  by have bound := ler_normD (F a) (F x-F a); rewrite addrC subrK in bound.
apply: le_trans (ler_wpM2r (real_power_nonnegative _ _) triangle) _.
rewrite mulrDl [leRHS](splitr eps).
exact: lerD h_initial h_tail.
Qed.

End WeightedHardyInfinity.
