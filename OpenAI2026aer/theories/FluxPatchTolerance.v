(** OpenAI (2026), Lemma 6.2. The two thresholds for the comparison patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxPatchTolerance.
Variable R : realType.

Variables (t0 tc r a : R) (m q : nat).

(** Source for [aer_flux_patch_tolerance]: blueprint pk:reverse.
    The two thresholds in Lemmas 2.5 and 2.7 and the two
    inequalities identifying the integer can be imposed
    before choosing the band. *)
Lemma aer_flux_patch_tolerance :
    0 < t0 -> 0 < tc -> 0 < r ->
    exists C, forall L e : R, 1 <= L -> C <= L -> 0 <= e <= L^-1 ->
      [ /\ e <= 1, 0 <= e <= t0, e/r <= 1/4,
        a* e/r*(1+q%:R) <= 1/4 & 2^+m* e <= tc ].
Proof.
move=> tp cp rp.
exists (Num.max (Num.max t0^-1 (4/r))
  (Num.max (4* a/r*(1+q%:R)) (2^+m/tc)))=> L e l1.
rewrite !ge_max=> /andP[/andP[t b] /andP[u v]] /andP[en cap].
have lp := lt_le_trans ltr01 l1.
have price (c : R) (cl : c <= L) : c* e <= 1.
  apply: (le_trans (ler_wpM2r en cl)).
  by apply: le_trans (ler_wpM2l (ltW lp) cap) _; rewrite mulfV ?gt_eqF.
split.
- by have := price 1 l1; rewrite mul1r.
- rewrite en /=; have := price _ t.
  by rewrite mulrC ler_pdivrMr // mul1r.
- rewrite ler_pdivlMr //; have le := price _ b.
  by rewrite (ltac:(by ring) : e/r*4 = 4/r* e).
- rewrite ler_pdivlMr //.
  have eqn : a* e/r*(1+q%:R)*4 = 4* a/r*(1+q%:R)* e by ring.
  by rewrite eqn; exact (price _ u).
have := price _ v.
by rewrite mulrAC ler_pdivrMr // mul1r.
Qed.

(** Source for [aer_flux_patch_small]: blueprint eq:pk:cube-range.
    The reciprocal density threshold also bounds the
    error used in selecting the integer. *)
Lemma aer_flux_patch_small (L d : R) (j : nat) :
    1 <= L -> (2 <= j)%N -> 0 <= d -> d <= (L^+j)^-1 ->
    0 <= L* d <= L^-1.
Proof.
move=> l1 big dn tiny.
have lp := lt_le_trans ltr01 l1.
have lo := mulr_ge0 (ltW lp) dn.
have eqn : L^-1 = L*(L^+2)^-1 by field; rewrite gt_eqF.
rewrite lo /= eqn (ler_pM2l lp).
apply: (le_trans tiny).
rewrite lef_pV2 ?posrE ?exprn_gt0 //.
exact (ler_weXn2l l1 big).
Qed.
End FluxPatchTolerance.
