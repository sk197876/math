(** OpenAI (2026), Lemma 2.7. A branch estimate at a prescribed
    upper bound for the normalised energy. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity RealPowerHalfNatural RealPowerExponentOrder
  RealExponentialUP RealExponentialSealed RealExponentialLaws GeometricPowerBounds.
From OpenAI2026aer Require Import DescentScale DescentBranch.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DescentLevel.
Variables (R : realType) (m : nat) (b s d t u beta K L : R).
Local Notation r := (aer_scale_radius b s).
Local Notation budget := (aer_scale_budget m b d).
Local Notation a := (aer_scale_ratio m b beta).
Local Notation w i := (r i * aer_level_height (budget i) u beta).
Local Notation E := (L*b/Num.sqrt t).
Hypotheses (mp : (0 < m)%N) (b1 : 1 < b) (sp : 0 < s) (dn : 0 <= d)
  (tp : 0 < t) (ep : 0 < beta) (eh : beta < 1/2)
  (em : m%:R*beta < 1) (kn : 0 <= K) (ln : 0 <= L).

(** Source for [aer_level_width]: blueprint lt:config,
    eq:lt:increment-sup. Apply interpolation to one increment. *)
Lemma aer_level_width i x :
  0 <= x -> x <= budget i -> x <= u -> r i*Num.sqrt x <= w i.
Proof.
move=> xn xy xu; apply: ler_wpM2l; last exact (aer_scale_interpolate ep eh xn xy xu).
exact (ltW (divr_gt0 sp (exprn_gt0 i (lt_trans ltr01 b1)))).
Qed.

(** Source for [aer_stopped_width]: blueprint lt:config,
    eq:lt:increment-sup. When the child stops, pay for the
    parent radius using the child's energy lower bound. *)
Lemma aer_stopped_width i :
  t <= budget i.+1 -> t <= u -> L * r i <= E * w i.
Proof.
move=> charge tu.
have bp := lt_trans ltr01 b1.
have sqp : 0 < Num.sqrt t by rewrite sqrtr_gt0.
have en := divr_ge0 (mulr_ge0 ln (ltW bp)) (ltW sqp).
have step := aer_level_width (ltW tp) charge tu.
have low : L * r i = E * (r i.+1 * Num.sqrt t).
  by rewrite aer_scale_radius_step [E * _]mulrA mulrAC
    (divfK (lt0r_neq0 sqp)) -mulrA [b * _]mulrC divfK ?gt_eqF.
rewrite low; apply: ler_wpM2l=> //.
apply: (le_trans step).
rewrite (aer_scale_interpolation_step m s beta i u bp dn).
have ratio := (andP (aer_scale_decay mp b1 ep em)).2.
apply: ler_piMl; last exact (ltW ratio).
apply: mulr_ge0.
- exact (ltW (divr_gt0 sp (exprn_gt0 i bp))).
exact (mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _)).
Qed.

Variable node : nat -> R -> Prop.
Hypothesis local : forall i z, node i z -> z <= L * r i.
Hypothesis step : forall i z, node i z ->
  (t <= budget i.+1 /\ t <= u) \/
  exists y x x', [ /\ node i.+1 y, 0 <= x <= budget i, 0 <= x' <= budget i.+1,
    x <= u /\ x' <= u & z <= y + K*(r i * Num.sqrt x + r i.+1 * Num.sqrt x') ].

(** Source for [aer_descent_level]: blueprint lt:config,
    eq:lt:config-sup. For u equal to the stopping threshold
    this includes all branches. For smaller u the bound holds
    on those branches whose energies never exceed u. *)
Theorem aer_descent_level z :
  node 0%N z ->
  z <= aer_branch_constant a K E * (s * aer_level_height d u beta).
Proof.
move=> nz.
have bp := lt_trans ltr01 b1.
have ratio := (andP (aer_scale_decay mp b1 ep em)).2.
have en : 0 <= E := divr_ge0 (mulr_ge0 ln (ltW bp)) (sqrtr_ge0 t).
have wn i : 0 <= w i.
  apply: mulr_ge0; first exact (ltW (divr_gt0 sp (exprn_gt0 i bp))).
  exact (mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _)).
have dec i := aer_scale_interpolation_step m s beta i u bp dn.
have next i v (nv : node i v) :
    v <= E * w i \/ exists y, node i.+1 y /\ v <= y + K * (w i + w i.+1).
  case: (step nv)=> [[tc tu]|[y [x [x' [ny /andP[x0 xb] /andP[x0' xb'] [xu xu'] hi]]]]].
  - left; exact (le_trans (local nv) (aer_stopped_width tc tu)).
  right; exists y; split=> //.
  exact (le_trans hi (lerD (lexx _) (ler_wpM2l kn
    (lerD (aer_level_width x0 xb xu) (aer_level_width x0' xb' xu'))))).
have hi := aer_branch_bound b1 sp ratio kn ln en wn dec local next nz.
by rewrite /aer_scale_radius /aer_scale_budget !expr0 divr1 mul1r in hi.
Qed.
End DescentLevel.
