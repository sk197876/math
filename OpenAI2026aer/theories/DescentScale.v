(** OpenAI (2026), Lemma 2.7. Scales and powers for
    the descent through a fixed number of dyadic generations
    at each step. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity RealPowerHalfNatural RealPowerExponentOrder
  RealExponentialUP RealExponentialSealed RealExponentialLaws GeometricPowerBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DescentScale.
Variables (R : realType) (m : nat).
Local Notation pow := (@real_power R).

(** Source for [aer_scale_radius]: blueprint lt:config,
    eq:lt:increment-two. The ratio of successive radii is 1/b. *)
Definition aer_scale_radius (b s : R) (i : nat) := s/b^+i.

(** Source for [aer_scale_budget]: blueprint lt:config,
    eq:lt:increment-sup. Divide the total energy bound
    by the mth power of the radius at generation i. *)
Definition aer_scale_budget (b d : R) (i : nat) := (b^+m)^+i*d.

(** Source for [aer_scale_ratio]: blueprint lt:config,
    eq:lt:config-sup. Interpolate the energy bound with
    the fixed local upper bound. *)
Definition aer_scale_ratio (b beta : R) := pow (b^+m) beta / b.

(** Source for [aer_level_height]: blueprint lt:config,
    eq:lt:increment-sup. Allow the local upper bound u to
    be smaller than the stopping threshold. *)
Definition aer_level_height (d u beta : R) := pow d beta * pow u (1/2-beta).

(** Source for [aer_power_exponent_strict]: blueprint lt:config,
    eq:lt:p-range. Compare the powers of the enlargement factor. *)
Lemma aer_power_exponent_strict (b p q : R) :
  1 < b -> p < q -> pow b p < pow b q.
Proof.
move=> b1 pq; have bp := lt_trans ltr01 b1.
have logp : 0 < RealExponential.logarithm b.
  by rewrite -(real_logarithm_one R) ltNge real_logarithm_order // -ltNge.
by rewrite !real_power_positive_base // ltNge real_exponential_order
  ler_pM2r // -ltNge.
Qed.

Variables (b s d beta : R).
Local Notation radius := (aer_scale_radius b s).
Local Notation budget := (aer_scale_budget b d).
Local Notation ratio := (aer_scale_ratio b beta).

(** Source for [aer_scale_radius_step]: blueprint lt:config,
    eq:lt:increment-two. *)
Lemma aer_scale_radius_step i : radius i.+1 = radius i / b.
Proof. by rewrite /aer_scale_radius exprSr invfM mulrA. Qed.

(** Source for [aer_scale_budget_identity]: blueprint lt:config,
    eq:lt:increment-sup. The total energy can vanish. *)
Lemma aer_scale_budget_identity i :
  0 < b -> budget i * (radius i)^+m = d*s^+m.
Proof.
move=> bp; rewrite /aer_scale_budget /aer_scale_radius exprMn exprVn.
rewrite -!exprM mulnC.
have rp := exprn_gt0 (i * m)%N bp.
by rewrite mulrC mulrA divfK ?gt_eqF // mulrC.
Qed.

(** Source for [aer_scale_decay]: blueprint lt:config,
    eq:lt:config-sup. The ratio is strictly below one for
    the whole range m beta < 1. *)
Lemma aer_scale_decay :
  (0 < m)%N -> 1 < b -> 0 < beta -> m%:R*beta < 1 -> 0 < ratio < 1.
Proof.
move=> mp b1 ep small; have bp := lt_trans ltr01 b1.
apply/andP; split.
- exact (divr_gt0 (real_power_strictly_positive _ (exprn_gt0 m bp)) bp).
have m0 : 0 < (m%:R : R) by rewrite ltr0n.
rewrite /aer_scale_ratio ltr_pdivrMr // mul1r.
rewrite -(real_power_natural_exponent m (ltW bp)) (real_power_positive_iterate (ltW bp) m0 ep).
have hi := aer_power_exponent_strict b1 small.
by rewrite (real_power_one_exponent (ltW bp)) in hi.
Qed.
(** Source for [aer_scale_interpolate]: blueprint lt:config,
    eq:lt:increment-sup. Use both upper bounds on the normalised
    energy, also when the energy is zero. *)
Lemma aer_scale_interpolate (x y u : R) :
  0 < beta -> beta < 1/2 -> 0 <= x -> x <= y -> x <= u ->
  Num.sqrt x <= aer_level_height y u beta.
Proof.
move=> ep eh xn xy xu; have hp : 0 < 1/2-beta by rewrite subr_gt0.
have split : Num.sqrt x = pow x beta * pow x (1/2-beta).
  case: (eqVneq x 0)=> [->|nz].
  - by rewrite sqrtr0 real_power_zero_base ?gt_eqF // mul0r.
  have xp : 0 < x by rewrite lt_neqAle eq_sym nz.
  by rewrite -real_power_add_exponents_positive // addrC subrK real_power_positive_square_root.
rewrite split; apply: ler_pM; try exact: real_power_nonnegative.
- exact (real_power_monotone xn xy ep).
exact (real_power_monotone xn xu hp).
Qed.

(** Source for [aer_scale_interpolation_step]: blueprint lt:config,
    eq:lt:config-sup. The interpolated bound decays geometrically. *)
Lemma aer_scale_interpolation_step (i : nat) (u : R) :
  0 < b -> 0 <= d ->
  radius i.+1*aer_level_height (budget i.+1) u beta =
    ratio * (radius i*aer_level_height (budget i) u beta).
Proof.
move=> bp dn.
have pos := ltW (exprn_gt0 m bp).
have nn := mulr_ge0 (exprn_ge0 i pos) dn.
rewrite /aer_level_height /aer_scale_ratio aer_scale_radius_step.
have step : budget i.+1 = b^+m * budget i by rewrite /aer_scale_budget exprS mulrA.
rewrite step (real_power_product beta pos nn).
by ring.
Qed.

(** Source for [aer_scale_small]: blueprint lt:config,
    infinite branches. The final bound by a constant times
    the radius can be made arbitrarily small. *)
Lemma aer_scale_small (C t : R) :
  1 < b -> 0 < t -> exists i, C * radius i < t.
Proof.
move=> b1 tp.
have [i hi] := geometric_powers_unbounded (C*s/t) b1.
exists i; rewrite /aer_scale_radius mulrA ltr_pdivrMr ?exprn_gt0 ?(lt_trans ltr01 b1) //.
by rewrite [ltRHS]mulrC; rewrite ltr_pdivrMr // in hi.
Qed.
End DescentScale.
