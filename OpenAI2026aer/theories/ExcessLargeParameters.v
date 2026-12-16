(** OpenAI (2026), Lemmas 5.1 and 5.2.
    Uniform room for all dilations. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates ExcessParameters
  ExcessStartRates ExcessCellCost.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessLargeParameters.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).
(** Source for [aer_excess_large_parameters]: blueprint ex:new-path and
    eq:ex:dilations. One half of the permitted change in
    logarithmic radius suffices to enlarge by T. *)
Theorem aer_excess_large_parameters Q H :
    (0 < Q)%N ->
    exists T0 : R, 1 < T0 /\ forall T, T0 <= T ->
    let F := rate Q T in
    aer_excess_parameters T F H /\ L T <= F/2.
Proof.
move=> qp.
have [r [r1 small]] := @aer_excess_parameters_large R Q H qp.
have [s [_ big]] := @aer_signed_rate_growth R Q 1 (1/2) qp ltr01
  (ltac:(by rewrite divr_gt0)).
exists (Num.max r s); split; first by apply: (lt_le_trans r1); rewrite le_max lexx.
move=> T; rewrite ge_max=> /andP[rt st] F.
have le := small _ rt; split=> //.
have [_ ln _ _ _] := le.
have low := (big T st).1.
rewrite (real_power_one_exponent (ltac:(by lra) : 0 <= L T)) in low.
by rewrite /F; lra.
Qed.

Variables T F : R.
Local Notation eta := (E (-(2*F))).
Local Notation rho := (@aer_excess_roof R T F).
Hypotheses (t1 : 1 < T) (fp : 4 <= F) (logT : L T <= F/2) (small : F^+4 <= T).

(** Source for [aer_excess_level_room]: blueprint eq:ex:future.
    The dimensional loss at the hit is below the
    gap between the initial and final levels. *)
Theorem aer_excess_level_room (L0 : R) :
    1 <= L0 -> L0 <= F ->
    eta*(L0+1) <= 1 /\ F^+2+L L0 < T/2.
Proof.
move=> l1 le.
have lp := lt_le_trans ltr01 l1.
have room : L0+1 <= E (2*F) by have := real_exponential_tangent laws (2*F);
  move: fp; lra.
split.
- by rewrite real_exponential_negative_inverse mulrC ler_pdivrMr
    ?(real_exponential_positive laws) // mul1r.
have low : L L0 <= F.
  have := real_exponential_tangent laws (L L0).
  by rewrite (real_exponential_logarithm laws lp); lra.
have sq : 16 <= F^+2 by move: fp; nra.
have high := ler_wpM2r (sqr_ge0 F) sq.
rewrite -exprD in high.
by have := le_trans high small; move: fp; nra.
Qed.

(** Source for [aer_excess_patch_room]: blueprint eq:ex:bank.
    This holds up to the original roof, including
    when the envelope already crossed its final level. *)
Theorem aer_excess_patch_room : 2*T*rho <= 1.
Proof.
have tp := lt_trans ltr01 t1.
have lp : 0 < rho := real_exponential_positive laws _.
have l0 : 0 <= L T by rewrite -real_logarithm_one real_logarithm_order ?ltr01 // ltW.
have high : F+L rho < 0.
  by rewrite /rho /aer_excess_roof (real_logarithm_exponential laws);
    move: fp; lra.
have step := @aer_excess_cell_room R T F (L rho) 0 (ltW t1) fp logT
  (ltac:(by rewrite addrC)).
by rewrite (real_exponential_logarithm laws lp) (real_exponential_zero laws) in step.
Qed.

(** Source for [aer_excess_strip_room]: blueprint ex:new-path. *)
Lemma aer_excess_strip_room c :
    0 < c -> c^-1 <= F ->
    rho <= c*eta^+2/T^+2 /\ rho <= c/T^+2.
Proof.
move=> cp low.
have lt : L T <= F by move: fp logT; lra.
have [/andP[ep e1] _ bound _] := @aer_excess_roof_range R T F t1 fp lt c cp low.
split=> //; apply: (le_trans bound).
apply: (ler_wpM2r (ltac:(by rewrite invr_ge0 sqr_ge0) : 0 <= (T^+2)^-1)).
by apply: (ler_piMr (ltW cp)); exact (exprn_ile1 2 (ltW ep) e1).
Qed.
End ExcessLargeParameters.
