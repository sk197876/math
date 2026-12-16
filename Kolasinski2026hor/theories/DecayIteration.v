(** Kolasiński, Remark 10.3. Choose the last radius in the
    geometric sequence below r, iterate the contraction, and
    use the next radius to bound the number of iterations. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import GeometricPowerBounds RealPower RealPowerDivision
  RealPowerContinuity RealPowerNaturalHausdorff RealPowerPositiveBaseIterate RealPowerLogarithm
  RealExponentialUP RealExponentialSealed RealExponentialLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayIteration.
Variables (R : realType) (zeta beta : R -> R) (r B alpha : R).
Local Notation c := ((2:R)^+20).
Local Notation kappa := (real_power c (- alpha)).

Theorem mk2_10_3_iterated_decay :
  0 < r -> 0 <= B -> 0 < alpha ->
  (forall s, 0 < s < r -> zeta s <= B) ->
  (forall s, 0 < s < r -> beta s <= zeta s) ->
  (forall s, 0 < c*s < r -> zeta s <= kappa*zeta (c*s)) ->
  forall s, 0 < s < r ->
  zeta s <= kappa^-1*real_power (s/r) alpha*B /\
  beta s <= (kappa^-1*real_power r (-alpha)*B)*real_power s alpha.
Proof.
move=> r0 B0 alpha0 upper beta_le contraction s /[dup] s_range /andP[s0 sr].
have c1 : 1 < c.
  have two1 : 1 < (2:R) by rewrite ltr1n.
  have pow1 : 1 <= (2:R)^+19 := exprn_ege1 19%N (ltW two1).
  have h := @ler_wpM2l R 2 (@ler0n R 2) _ _ pow1.
  by rewrite mulr1 -exprS in h; exact: lt_le_trans two1 h.
have c0 := lt_trans ltr01 c1.
have k0 : 0 < kappa := real_power_strictly_positive _ c0.
have iteration j : forall t, 0 < t -> c^+j*t < r -> zeta t <= kappa^+j*B.
  elim: j=> [|j ih] t t0.
  - rewrite !expr0 !mul1r=> tr; by apply: upper; rewrite t0 tr.
  have ct0 := mulr_gt0 c0 t0.
  rewrite exprSr -mulrA=> tr.
  have scale_ge1 : 1 <= c^+j := exprn_ege1 j (ltW c1).
  have ct_le : c*t <= c^+j*(c*t) by rewrite -[leLHS]mul1r ler_pM2r.
  have ct_lt := le_lt_trans ct_le tr.
  have step := contraction t (andb_true_intro (conj ct0 ct_lt)).
  apply: le_trans step _.
  by rewrite (exprS kappa j) -(mulrA kappa (kappa^+j) B);
    exact: (@ler_wpM2l R kappa (ltW k0) _ _ (ih _ ct0 tr)).
have crossing : exists j, r <= c^+j*s.
  have [j hj] := @geometric_powers_unbounded R c (r/s) c1.
  exists j; apply: ltW; by move: hj; rewrite ltr_pdivrMr.
have [j hj minimum] := ex_minnP crossing.
case: j hj minimum=> [|j] next minimum.
- by move: next; rewrite expr0 mul1r leNgt sr.
have before : c^+j*s < r.
  rewrite ltNge; apply/negP=> past.
  by move: (minimum j past); rewrite leqNgt ltnSn.
have size := iteration j s s0 before.
have p0 : 0 < c^+j.+1 := exprn_gt0 j.+1 c0.
have inverse_size : (c^+j.+1)^-1 <= s/r.
  by rewrite ler_pdivlMr // mulrC ler_pdivrMr // (mulrC s).
have ip0 : 0 <= (c^+j.+1)^-1 by rewrite invr_ge0 ltW.
have increase := @real_power_monotone R (c^+j.+1)^-1 (s/r) alpha ip0 inverse_size alpha0.
have power_identity i : real_power (c^+i)^-1 alpha = kappa^+i.
  have ci0 : 0 < c^+i := exprn_gt0 i c0.
  rewrite (@real_power_inverse_base R _ _ ci0) -real_power_negative_exponent //.
  rewrite -(@real_power_natural_exponent R c i (ltW c0)) real_power_positive_base_iterate // (mulrC i%:R (-alpha)).
  rewrite -(@real_power_positive_base_iterate R c (-alpha) i%:R c0).
  exact: real_power_natural_exponent (real_power_nonnegative _ _).
rewrite power_identity (exprS kappa j) in increase.
have ik0 : 0 <= kappa^-1 by rewrite invr_ge0 ltW.
have weighted := @ler_wpM2l R kappa^-1 ik0 _ _ increase.
rewrite mulrA mulVf ?gt_eqF // mul1r in weighted.
have bound := le_trans size (@ler_wpM2r R B B0 _ _ weighted).
split; first exact bound.
apply: le_trans (le_trans (beta_le s s_range) bound) _.
have ir0 : 0 <= r^-1 by rewrite invr_ge0 ltW.
rewrite (@real_power_product R s r^-1 alpha (ltW s0) ir0)
  (@real_power_inverse_base R r alpha r0) -(@real_power_negative_exponent R r alpha r0).
have same : kappa^-1*(real_power s alpha*real_power r (-alpha))*B =
  (kappa^-1*real_power r (-alpha)*B)*real_power s alpha by ring.
by rewrite same.
Qed.

End DecayIteration.

Section DecayLogarithmicExponent.
Variable R : realType.
Local Notation c := ((2:R)^+20).
Local Notation log := (@RealExponential.logarithm R).

Definition mk2_10_3_decay_exponent (kappa : R) := log (kappa^-1)/(20*log 2).

Lemma mk2_10_3_decay_exponent_value kappa :
  0 < kappa < 1 -> let alpha := mk2_10_3_decay_exponent kappa in
  0 < alpha /\ real_power c (- alpha) = kappa.
Proof.
move=> /andP[k0 k1].
pose a := mk2_10_3_decay_exponent kappa.
have two0 := @ltr0n R 2.
have log2 : 0 < log 2.
  by rewrite -(@real_logarithm_one R) ltNge real_logarithm_order ?ltr01 ?two0 // -ltNge ltr1n.
have den0 : 0 < 20*log 2 by rewrite mulr_gt0 ?ltr0n.
have log_inv : 0 < log (kappa^-1).
  by rewrite real_logarithm_inverse // oppr_gt0 -(@real_logarithm_one R) ltNge real_logarithm_order ?ltr01 // -ltNge.
split; first exact: divr_gt0 log_inv den0.
have log_c : log c = 20*log 2.
  by rewrite -(@real_power_natural_exponent R 2 20%N (ltW two0)) real_logarithm_power.
have c0 : 0 < c := exprn_gt0 _ two0.
rewrite real_power_positive_base // log_c.
have identity : (-a)*(20*log 2) = log kappa.
  by rewrite /a /mk2_10_3_decay_exponent mulNr divfK ?gt_eqF // real_logarithm_inverse // opprK.
by rewrite identity (real_exponential_logarithm (@RealExponential.laws R)).
Qed.

Corollary mk2_10_3_iterated_decay_of_contraction (zeta beta : R -> R) (r B kappa : R) :
  0 < r -> 0 <= B -> 0 < kappa < 1 ->
  (forall s, 0 < s < r -> zeta s <= B) ->
  (forall s, 0 < s < r -> beta s <= zeta s) ->
  (forall s, 0 < c*s < r -> zeta s <= kappa*zeta (c*s)) ->
  let alpha := mk2_10_3_decay_exponent kappa in
  forall s, 0 < s < r ->
  zeta s <= kappa^-1*real_power (s/r) alpha*B /\
  beta s <= (kappa^-1*real_power r (-alpha)*B)*real_power s alpha.
Proof.
move=> r0 B0 k_range upper beta_le contraction alpha s s_range.
have [a0 value] := mk2_10_3_decay_exponent_value k_range.
change (is_true (0 < alpha)) in a0.
change (real_power c (-alpha) = kappa) in value.
have h := @mk2_10_3_iterated_decay R zeta beta r B alpha r0 B0 a0 upper beta_le.
by rewrite value in h; exact: h contraction s s_range.
Qed.

Corollary mk2_10_3_iterated_decay_with_supremum (zeta beta : R -> R) (r kappa : R) :
  0 < r -> 0 < kappa < 1 -> (exists B, forall s, 0 < s < r -> zeta s <= B) ->
  (forall s, 0 < s < r -> 0 <= zeta s) ->
  (forall s, 0 < s < r -> beta s <= zeta s) ->
  (forall s, 0 < c*s < r -> zeta s <= kappa*zeta (c*s)) ->
  let Z := sup [set z : R | exists s, 0 < s < r /\ z = zeta s] in
  let alpha := mk2_10_3_decay_exponent kappa in
  forall s, 0 < s < r ->
    zeta s <= kappa^-1*real_power (s/r) alpha*Z /\
    beta s <= (kappa^-1*real_power r (-alpha)*Z)*real_power s alpha.
Proof.
move=> r0 k_range [B bound] nonnegative beta_le contraction Z alpha s s_range.
have midpoint : 0 < r/2 < r.
  apply/andP; split; first by rewrite divr_gt0 ?ltr0n.
  by rewrite ltr_pdivrMr ?ltr0n // -[ltLHS]mulr1 ltr_pM2l // ltr1n.
pose values := [set z : R | exists t, 0 < t < r /\ z=zeta t].
have top : has_sup values.
  split; first by exists (zeta (r/2)), (r/2).
  by exists B=> z [t [tr ->]]; exact: bound.
have upper t : 0 < t < r -> zeta t <= Z.
  move=> tr; apply: (sup_upper_bound top).
  by exists t.
have Z0 := le_trans (nonnegative (r/2) midpoint) (upper (r/2) midpoint).
exact: (@mk2_10_3_iterated_decay_of_contraction zeta beta r Z kappa r0 Z0 k_range upper beta_le contraction s s_range).
Qed.

End DecayLogarithmicExponent.
