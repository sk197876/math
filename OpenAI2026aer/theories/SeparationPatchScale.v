(** OpenAI (2026), Proposition 4.3. The scale in
    Lemma 2.7 and the common tolerance in the chain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationDepth SeparationEnvelope SeparationAllowance.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationPatchScale.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variable m : nat.
Local Notation j := (@aer_separation_depth R).
Local Notation bottom := (@aer_separation_bottom R).
Local Notation env := (@aer_separation_envelope R).
Local Notation tol := (@aer_separation_tolerance R).
Variables (D C1 : R).
Local Notation K := ((10:R)^+m*D).

(** Source for [aer_separation_patch_constant]: blueprint
    eq:ct:motion-budget. The constant includes the factor
    in the choice of the density for Lemma 2.7. *)
Definition aer_separation_patch_constant :=
  C1/16*Num.sqrt (2^+m*K).
Local Notation C := aer_separation_patch_constant.

(** Source for [aer_separation_patch_scales]: blueprint
    ct:new-matching. A working radius u gives a test at
    radius u/10 and a majority ball of radius u/16. *)
Lemma aer_separation_patch_scales (z e : R) :
  [ /\ 5*(z/10) = z/2, 20*(z/10) = 2*z,
    5*(z/10)/8 = z/16 & K*e*(z/10)^+m = D*e*z^+m ].
Proof.
split; [by field|by field|by field|].
have id : 10*(z/10) = z by field.
have splitz : z^+m = (10:R)^+m*(z/10)^+m by rewrite -exprMn id.
by rewrite splitz; ring.
Qed.

(** Source for [aer_separation_patch_tolerance]: blueprint
    eq:ct:motion-budget. Heights are measured on the
    original surface. In the tolerance this amounts to
    replacing b by b plus the logarithm of the scale. *)
Theorem aer_separation_patch_tolerance (a N J b T : R) (i : nat) (u : R) :
  0 < a -> 0 <= D -> 0 <= C1 -> 0 <= N -> 0 <= J -> 1 <= T ->
  16+J*(20*N+7)+2*2 <= L T -> (L T)^+201 <= b -> b <= T ->
  (i <= 2*j N T+4)%N -> bottom b T/T^+4 <= u ->
  C1*(a*u/16)*Num.sqrt (2^+m*(K*env J T i u)) <= tol C (b+L a) T.
Proof.
move=> ap dn c1 np jp t1 high poly bt idx low.
have cn : 0 <= C := mulr_ge0 (divr_ge0 c1 (ler0n R 16)) (sqrtr_ge0 _).
have le := @aer_separation_tolerance_bound R C b T N J i u cn np jp t1
  high poly bt idx low.
have kn := mulr_ge0 (exprn_ge0 m (ler0n R 2))
  (mulr_ge0 (exprn_ge0 m (ler0n R 10)) dn).
have eqn : tol C (b+L a) T = a*tol C b T.
  by rewrite /tol (real_exponential_add laws) (real_exponential_logarithm laws ap); ring.
rewrite eqn; apply: le_trans (ler_wpM2l (ltW ap) le).
by rewrite [2^+m*(_*_)]mulrA (@sqrtrM R _ _ kn) /C le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End SeparationPatchScale.
