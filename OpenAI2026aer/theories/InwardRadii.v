(** OpenAI (2026), Proposition 8.3, blueprint in:bootstrap.
    Return to the radius variable. The selected radii form a strictly
    decreasing sequence converging to zero. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives PuncturedRealLinearLimits
  ScalarAbsoluteValueCurve RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  InwardErrors InwardPointwise InwardBootstrap InwardDoubling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardRadii.
Variable R : realType.
Local Notation D := (@has_real_curve_derivative R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Variables m C c a : R.
Variables A H N w v h eta : R -> R.
Local Notation P := (fun s => A s/H s).
Local Notation dP := (fun s => P s*h s-v s).
Hypothesis inward : aer_inward_estimates m C c a A H N w v h eta.

(** Source for [aer_inward_radius]: blueprint in:bootstrap,
    the change of variables s = -log r. *)
Lemma aer_inward_radius (r b : R) :
  0 < r -> (r <= E (-b)) = (b <= - L r).
Proof.
by move=> r0; rewrite -[leLHS](real_exponential_logarithm laws r0)
  real_exponential_order lerNr.
Qed.

(** Source for [aer_inward_radius_shift]: blueprint in:bootstrap,
    eq:in:doubling. *)
Lemma aer_inward_radius_shift (r l : R) :
  0 < r -> 0 < l -> - L (l*r) = - L r + - L l.
Proof. by move=> r0 l0; rewrite real_logarithm_product // opprD addrC. Qed.

(** Source for [aer_inward_doubling]: blueprint in:bootstrap,
    eq:in:doubling. The initial radius and the bound on P can be
    chosen independently of the ratio of the two radii. *)
Theorem aer_inward_doubling :
  exists r0 B, 0 < r0 /\ 1 <= B /\
    (forall r, 0 < r <= r0 -> `|P (-L r)| <= B) /\
    forall l, 0 < l < 1 -> exists u U, 0 < u /\ 0 < U /\
      forall r, 0 < r <= r0 ->
        u*H (-L r) <= H (-L (l*r)) <= U*H (-L r).
Proof.
have [b [B [ab [B1 bounds]]]] := aer_inward_energy_bound inward.
exists (E (-b)), B; split; first exact: real_exponential_positive laws _.
split=> //; split.
- move=> r /andP[r0 small]; rewrite (aer_inward_radius _ r0) in small.
  by have [bound _ _ _] := bounds _ small.
move=> l /andP[l0 l1]; have d0 : 0 <= - L l.
  by rewrite oppr_ge0 -(@real_logarithm_one R) real_logarithm_order ?ltW.
exists (E (-(12+2*aer_energy_constant m B)*(-L l)-4*B)), (E (m*(-L l))).
split; first exact: real_exponential_positive laws _.
split; first exact: real_exponential_positive laws _.
move=> r /andP[r0 small]; rewrite (aer_inward_radius _ r0) in small.
rewrite (aer_inward_radius_shift r0 l0).
exact: (aer_inward_height_comparison inward ab bounds small d0).
Qed.

(** Source for [aer_selected_radii]: blueprint in:bootstrap,
    last assertion of Proposition 8.3. We use disjoint intervals
    of length one separated by gaps of length one in inward time. *)
Theorem aer_selected_radii :
  exists (r : nat -> R) M,
    (forall j, 0 < r j.+1 < r j) /\
    (forall e, 0 < e -> exists k, forall j, (k <= j)%N -> r j < e) /\
    (forall j, 0 < r j <= E (-a) /\
       (w (-L (r j)))^+2 <= M /\ N (-L (r j)) <= M).
Proof.
have [b [B [ab [B1 bounds]]]] := aer_inward_energy_bound inward.
pose M := 2*(aer_energy_constant m B+2*B+1).
pose start := fun j : nat => b + 2*j%:R.
have begin j : b <= start j by rewrite /start lerDl mulr_ge0 ?ler0n.
have pick j : exists t, start j <= t <= start j + 1 /\
    (w t)^+2 <= M /\ N t <= M+2.
  exact: (aer_select_inward_time inward ab bounds (begin j)).
have [t chosen] := choice pick.
have lower j := (andP (chosen j).1).1.
exists (fun j => E (-t j)), (M+2); split.
- move=> j; rewrite (real_exponential_positive laws) (real_exponential_strict_order laws) ltrN2 /=.
  have hi := (andP (chosen j).1).2.
  have lo := lower j.+1.
  by rewrite /start ?natrS in hi lo; lra.
split.
- move=> e e0.
  pose x := -L e-b.
  have beyond := archi_boundP (normr_ge0 x).
  exists (Num.Def.archi_bound `|x|)=> j kj.
  have high : x < j%:R by apply: lt_le_trans (le_lt_trans (ler_norm x) beyond) _; rewrite ler_nat.
  rewrite -[ltRHS](real_exponential_logarithm laws e0) (real_exponential_strict_order laws).
  have pos : 0 <= (j%:R:R) by rewrite ler0n.
  have lo := lower j.
  by rewrite /start /x in lo high; lra.
move=> j; have [/andP[lo _] [wr Nr]] := chosen j.
split.
- rewrite (real_exponential_positive laws) real_exponential_order lerN2 /=.
  exact: (le_trans ab (le_trans (begin j) lo)).
by rewrite (real_logarithm_exponential laws) opprK; split=> //; lra.
Qed.
End InwardRadii.
