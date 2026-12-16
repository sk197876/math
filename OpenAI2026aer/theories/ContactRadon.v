(** OpenAI (2026), Lemma 4.1. Integration against the
    finite measures on the set of representatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  finmap boolp cardinality functions classical_sets reals constructive_ereal topology normedtype lra ring.
From Federer Require Import RealMetricBackground MeasureUP RadonMeasureUP
  CompactSupportFunctionUP CompactMetricSeparability SubtypeCompactHausdorff
  MonotoneDaniellIntegralUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactProbability ContactAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Radon.
Variable R : realType.
Variable X : metricType R.
Local Notation line := (real_line_metric R).
Local Notation CC := (@compactly_supported_continuous_functions R X).
Local Notation T := (@setT X).
Local Notation value := (@radon_value R X).
Local Notation act := (@aer_contact_action R X T).
Hypothesis cx : compact T.

(** Source for [aer_contact_radon_action]: blueprint ct:new-projection.
    The mass of a positive measure bounds its action on functions
    of absolute value at most one. *)
Theorem aer_contact_radon_action mu : is_measure mu -> is_radon_measure mu ->
    act (value mu) (value mu (fun _ => 1)).
Proof.
move=> hm hr.
have one : CC (fun _ => 1).
  apply: (@aer_contact_test R X cx (fun _ => 1))=> x; exact: cvg_cst.
constructor.
- exact: radon_value_nonnegative hm hr one (fun _ => ler01).
- move=> f g cf cg.
  exact: radon_value_add hm hr (aer_contact_test cx cf) (aer_contact_test cx cg).
- move=> a f cf.
  exact: (@radon_value_scale R X mu a f hm hr (aer_contact_test cx cf)).
- move=> f e cf _ le.
  have vb c : value mu (fun _ => c) = c * value mu (fun _ => 1).
    have h := @radon_value_scale R X mu c _ hm hr one.
    have eq : (fun _ : X => c) = (fun _ => c * 1).
      by apply: funext=> x; rewrite mulr1.
    by rewrite eq.
  have test c : CC (fun _ => c).
    apply: (@aer_contact_test R X cx (fun _ => c))=> x; exact: cvg_cst.
  have tf := aer_contact_test cx cf.
  have cmp := monotone_daniell_integral_monotone (radon_value_daniell hm hr).
  rewrite ler_norml mulrC -mulNr -!vb; apply/andP; split.
  + apply: cmp (test _) tf _=> x.
    by have h := le x I; rewrite ler_norml in h; exact: (andP h).1.
  + apply: cmp tf (test _) _=> x.
    by have h := le x I; rewrite ler_norml in h; exact: (andP h).2.
Qed.

(** Source for [aer_contact_difference_action]: blueprint ct:new-projection.
    Subtracting a scaled functional adds the scaled bound to
    the original one. *)
Lemma aer_contact_difference_action A B a b (m : R) :
    act A a -> act B b -> 0 <= m ->
    act (fun f => A f - m * B f) (a + m * b).
Proof.
move=> ha hb mp.
constructor.
- apply: addr_ge0 (aer_contact_action_norm ha) _.
  exact: mulr_ge0 mp (aer_contact_action_norm hb).
- move=> f g cf cg.
  rewrite (@aer_contact_action_add R X T _ _ ha f g cf cg)
    (@aer_contact_action_add R X T _ _ hb f g cf cg); ring.
- move=> c f cf.
  rewrite (@aer_contact_action_scale R X T _ _ ha c f cf)
    (@aer_contact_action_scale R X T _ _ hb c f cf); ring.
- move=> f e cf ep le.
  apply: le_trans (ler_normB _ _) _.
  rewrite normrM (ger0_norm mp).
  have h := lerD (@aer_contact_action_bound R X T _ _ ha f e cf ep le)
    (ler_wpM2l mp (@aer_contact_action_bound R X T _ _ hb f e cf ep le)).
  rewrite [m * (b * e)]mulrA -mulrDl in h.
  exact h.
Qed.
End Radon.
