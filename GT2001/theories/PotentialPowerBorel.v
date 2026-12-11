(** Gilbarg and Trudinger (2001), Lemmas 7.12 and 7.14, pp. 159–161.
    The kernel powers and the Hölder factors are Borel when the
    underlying nonnegative functions are Borel. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import RealMetricBackground NormMetricScaleContinuity
  IntervalBumpFunctions RealPower RealPowerContinuity RealReciprocalBorel
  BorelFunctionUP BorelFunctionBasic.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialPowerBorel.
Variable R : realType.
Local Notation M := (real_line_metric R).
Variable T : topologicalType.
Variable g : T -> M.
Hypotheses (hG : is_borel_function g) (hG0 : forall x, 0 <= g x).

Local Lemma gt_7_12_positive_power_borel p :
  0 < p -> is_borel_function (fun x => (real_power (g x) p : M)).
Proof.
move=> hp.
pose f (x : M) := (Order.max 0 x : M).
have hF : continuous f.
  apply: (@metric_fixed_lipschitz_continuous R M M f 1 (@ler01 R)).
  move=> a b; rewrite !real_line_metric_distanceE mul1r.
  exact: max0_lipschitz.
have hPow := @real_power_continuous_comp R [the topologicalType of M] f p hF
  (ltac:(by move=> x; rewrite /f le_max lexx)) hp.
have h := @borel_function_composition T [the topologicalType of M] [the topologicalType of M]
  g (fun x => (real_power (f x) p : M)) hG (continuous_borel_function hPow).
have e : ((fun x => (real_power (f x) p : M)) \o g) =
    (fun x => (real_power (g x) p : M)).
  by apply: funext=> x; rewrite /comp /f max_r ?hG0.
by rewrite e in h.
Qed.

Theorem gt_7_12_power_borel p :
  is_borel_function (fun x => (real_power (g x) p : M)).
Proof.
case: (ltgtP p 0)=> [hp|hp|->].
- have gp : 0 < -p by rewrite oppr_gt0.
  have h := @borel_function_composition T [the topologicalType of M] [the topologicalType of M]
    (fun x => (real_power (g x) (-p) : M)) (fun t => (t^-1 : M))
    (@gt_7_12_positive_power_borel (-p) gp) (@real_reciprocal_borel R).
  have e : ((fun t : M => (t^-1 : M)) \o (fun x => (real_power (g x) (-p) : M))) =
      fun x => (real_power (g x) p : M).
    apply: funext=> x; rewrite /comp.
    case: (eqVneq (g x) 0)=> [->|hx].
    + have hN : p != 0 by apply/eqP=> hp0; move: hp; rewrite hp0 ltxx.
      have hN2 : -p != 0 by rewrite oppr_eq0.
      by rewrite (real_power_zero_base hN) (real_power_zero_base hN2) invr0.
    have hx0 : 0 < g x by rewrite lt_neqAle eq_sym hx hG0.
    by rewrite -real_power_negative_exponent // opprK.
  by rewrite e in h.
- exact: gt_7_12_positive_power_borel.
have e : (fun x => (real_power (g x) 0 : M)) = (fun _ : T => (1 : M)).
  by apply: funext=> x; rewrite real_power_zero_exponent.
rewrite e; apply: continuous_borel_function=> x; exact: cvg_cst.
Qed.
End PotentialPowerBorel.
