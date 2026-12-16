(** OpenAI (2026), Lemma 7.2. Choice of physical scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureScale.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).

(** Source for [aer_failure_root]: blueprint
    eq:ce:physicalparameters. Take the inverse of the
    prescribed order of differentiation for sigma. *)
Lemma aer_failure_root (J : nat) (M u : R) :
  (0 < J)%N -> 0 < M <= u^+J -> 0 < u ->
  exists s, 0 < s <= u /\ s^+J = M.
Proof.
move=> jp /andP[mp high] up.
have jp0 : 0 < (J%:R:R) by rewrite ltr0n.
pose s := E (L M/J%:R).
have sp := real_exponential_positive laws (L M/J%:R).
have equal : s^+J = M.
  by rewrite /s -real_exponential_natural_multiple mulrC divfK ?(gt_eqF jp0) //
    (real_exponential_logarithm laws mp).
exists s; split=> //.
have le : s <= u.
  rewrite -(@ler_pXn2r _ J) ?nnegrE //; try exact (ltW sp); try exact (ltW up).
  by rewrite equal.
exact (introT andP (conj sp le)).
Qed.

(** Source for [aer_failure_powers]: blueprint
    eq:ce:physicalparameters. Monotonicity of the powers
    for radii at most one. *)
Lemma aer_failure_powers (s : R) (i j : nat) :
    0 <= s <= 1 -> (i <= j)%N -> s^+j <= s^+i.
Proof.
move=> /andP[sn su] ij.
rewrite -(subnK ij) exprD.
apply: (ler_piMl (exprn_ge0 _ sn)).
by have := lerXn2r (j-i)%N sn ler01 su; rewrite expr1n.
Qed.

(** Source for [aer_failure_tolerance]: blueprint
    eq:ce:physicalparameters. The normalised tolerance
    dominates the j-th power of the physical radius
    even far down the sequence of fitting balls. *)
Theorem aer_failure_tolerance (s ell : R) (J j : nat) :
    (0 < J < j)%N -> 0 < ell <= s -> s <= 1 ->
    let M := s^+J in
    let a := M*(ell/s)^+j.-1 in
    [ /\ 0 < a <= M, M <= s & ell^+j <= a ].
Proof.
move=> /andP[jp large] /andP[ep es] su M a.
have sp := lt_le_trans ep es.
have sn : 0 <= s <= 1 by rewrite (ltW sp) su.
have rp := divr_gt0 ep sp.
have rn : 0 <= ell/s <= 1 by rewrite (ltW rp) /= ler_pdivrMr // mul1r.
have mp := exprn_gt0 J sp.
have ap := mulr_gt0 mp (exprn_gt0 j.-1 rp).
have upper : a <= M.
  apply: (ler_piMr (ltW mp)).
  by have := aer_failure_powers rn (leq0n j.-1); rewrite expr0.
split; first exact (introT andP (conj ap upper)).
- by have := aer_failure_powers sn jp; rewrite expr1.
have eqn : ell^+j = s^+j*(ell/s)^+j.
  by rewrite -exprMn [s*(ell/s)]mulrC divfK ?(gt_eqF sp).
rewrite eqn.
exact (ler_pM (ltW (exprn_gt0 _ sp)) (ltW (exprn_gt0 _ rp))
  (aer_failure_powers sn (ltnW large)) (aer_failure_powers rn (leq_pred j))).
Qed.
End FailureScale.
