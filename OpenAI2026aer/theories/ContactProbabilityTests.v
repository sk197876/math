(** OpenAI (2026), Lemma 4.1. Continuous tests for
    probabilities on compact metric spaces. *)
From mathcomp Require Import all_boot all_order all_algebra
  finmap boolp cardinality functions classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import RealMetricBackground MeasureUP RadonMeasureUP
  CompactSupportFunctionUP CompactMetricSeparability SubtypeCompactHausdorff
  CompactOpenContentUP ExtendedRealBoundsUP MeasureSupport MeasureSupportLaws
  MonotoneDaniellIntegralUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactProbability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Cluster.
Variable R : realType.
Variable X : metricType R.
Local Notation line := (real_line_metric R).
Local Notation T := (@setT X).
Local Notation M := (allard_weak_space R X).
Local Notation valm := (@radon_value R X).
Local Notation prob := (@aer_contact_probability R X).
Hypothesis cx : compact T.

Local Notation CC := (@compactly_supported_continuous_functions R X).

(** Source for [aer_contact_constant]: blueprint ct:new-selfmax.
    The integral of a constant is that constant. *)
Lemma aer_contact_constant (mu : M) (a : R) :
    prob mu -> valm mu (fun _ => a) = a.
Proof.
move=> [hm [hr mass]].
have one : CC (fun _ => 1).
  apply: (@aer_contact_test R X cx (fun _ => 1))=> x; exact: cvg_cst.
rewrite (aer_contact_mass cx hm hr) in mass.
have value : valm mu (fun _ => 1) = 1 by case: mass.
have eq : (fun _ : X => a) = (fun _ => a * 1).
  by apply: funext=> x; rewrite mulr1.
by rewrite eq (@radon_value_scale R X mu a _ hm hr one) value mulr1.
Qed.

(** Source for [aer_contact_average_bound]: blueprint ct:new-weak-uniform.
    Averaging preserves a uniform one-sided bound on the difference. *)
Lemma aer_contact_average_bound (mu : M) (f g : X -> line) (e : R) :
    prob mu -> continuous f -> continuous g ->
    (forall x, f x <= g x + e) -> valm mu f <= valm mu g + e.
Proof.
move=> pr cf cg le.
have [hm [hr _]] := pr.
have ce : continuous (fun _ : X => (e : line)) by move=> x; exact: cvg_cst.
have ca : continuous (fun x => (g x + e : line)).
  move=> x; exact: (@continuousD R R^o X g (fun _ => e) x (cg x) (ce x)).
have h := monotone_daniell_integral_monotone (radon_value_daniell hm hr)
  (aer_contact_test cx cf) (aer_contact_test cx ca) le.
by rewrite (@radon_value_add R X mu g _ hm hr
  (aer_contact_test cx cg) (aer_contact_test cx ce))
  (@aer_contact_constant mu e pr) in h.
Qed.

(** Source for [aer_contact_positive_test]: blueprint ct:new-selfmax.
    Every open neighbourhood of a point in the support admits
    a continuous test of positive integral supported therein. *)
Lemma aer_contact_positive_test (mu : M) x (V : set X) :
    prob mu -> measure_support mu x -> open V -> V x ->
    exists f : X -> line, continuous f /\ 0 < valm mu f /\
      forall y, 0 < f y -> V y.
Proof.
move=> [hm [hr _]] supp op hx.
have hp := (@measure_support_positive_neighborhood R X mu hm _
  (measure_support_specification mu) x).1 supp V op hx.
have [D [count denseD]] := compact_metric_countable_dense_set cx.
have ha := allard_2_6_2_federer_to_allard hm hr.
have sup := @allard_radon_open_supremum R X D count denseD
  (compact_space_locally_compact cx) mu V ha op.
apply: contrapT=> bad.
have le : (mu V <= 0)%E.
  apply: (extended_real_supremum_least sup)=> _ [f [[cf [_ incl]] ->]].
  rewrite lee_fin leNgt; apply/negP=> pf.
  apply: bad; exists f; split; first exact cf.1.
  split=> // y hy; apply: incl; apply: subset_closure.
  by move=> e; rewrite e ltxx in hy.
by rewrite leNgt hp in le.
Qed.
End Cluster.
