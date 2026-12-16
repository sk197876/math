(** OpenAI (2026), Lemma 4.1. A finite signed Borel
    measure on the ambient space gives a bounded functional
    on a compact space of representatives. No compact support
    of the original measure is required. *)
From mathcomp Require Import all_boot all_order all_algebra
  finmap boolp cardinality functions classical_sets reals constructive_ereal ereal topology
  normedtype ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic TopologicalBorel BorelFunctionUP
  BorelFunctionBasic MeasurableFunctionUP PartialFunctionBasic
  PartialFunctionPreimages TotalScalarLpUP FiniteMeasureEssentialBoundIntegrable
  SummableRealFunctionUP SummableRealArithmetic MeasureIntegralUP
  StieltjesDistributionFunction CompactSupportUniformBound
  RealNormUP NormMetric ScalarApproximateTargetTopology.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactProbability ContactAction ContactRadon.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section FiniteMeasures.
Variable R : realType.
Variable X : metricType R.
Local Notation line := (real_line_metric R).
Local Notation target := (real_norm_metric_space (scalar_absolute_value_norm R)).
Local Notation measure := (set X -> \bar R).
Local Notation value := (@radon_value R X).

(** Source for [aer_contact_finite_measure]: blueprint ct:new-conventions.
    A measure in the sense of Federer is defined on all sets.
    Here all Borel sets are measurable and the mass is finite. *)
Record aer_contact_finite_measure (mu : measure) : Prop := {
  (** Source for [aer_contact_is_measure]: ct:new-conventions. *)
  aer_contact_is_measure : is_measure mu;
  (** Source for [aer_contact_borel_sets]: ct:new-conventions. *)
  aer_contact_borel_sets : forall B, borel_set B -> measure_measurable mu B;
  (** Source for [aer_contact_finite]: ct:new-conventions. *)
  aer_contact_finite : (mu setT < +oo)%E
}.

(** Source for [aer_contact_signed_mass]: blueprint ct:new-conventions.
    A signed measure is represented by a difference of two
    finite positive measures. *)
Definition aer_contact_signed_mass (mu nu : measure) :=
  fine (mu setT) - fine (nu setT).

Variable Z : metricType R.
Variable p : X -> Z.

(** Source for [aer_contact_pull]: blueprint ct:new-smoothing.
    Compose the test with the choice of a representative
    before taking its integral. *)
Definition aer_contact_pull (mu : measure) (f : Z -> R) :=
  value mu (fun x => f (p x)).
Local Notation A := aer_contact_pull.

(** Source for [aer_contact_signed]: blueprint ct:new-smoothing.
    Integration against the signed source. *)
Definition aer_contact_signed (mu nu : measure) (f : Z -> R) :=
  A mu f - A nu f.

Hypothesis cz : compact (@setT Z).
Hypothesis bp : is_borel_function p.
Variable mu : measure.
Hypothesis fm : aer_contact_finite_measure mu.
Let hm := aer_contact_is_measure fm.
Let small := aer_contact_finite fm.

(** Source for [aer_contact_pull_test]: blueprint ct:new-smoothing.
    Every continuous test on the compact space is bounded
    and its pullback is measurable. *)
Theorem aer_contact_pull_test (f : Z -> line) :
    continuous f ->
    is_measure_integral mu (real_total_integrand (fun x => f (p x)))
      (A mu f)%:E.
Proof.
move=> cf.
have [b [b0 bound]] := compact_support_uniform_bound (aer_contact_test cz cf).
have cf' : continuous (f : Z -> target).
  move=> z; exact (@continuous_comp Z line target f id z (cf z)
    (@real_scalar_norm_identity_continuous R (f z))).
have h : @is_measure_measurable_function R X target mu (total_scalar_function
    (fun x => f (p x))).
  constructor.
  - rewrite /total_scalar_function partial_function_total_domain.
    exact: measure_almost_everywhere_true hm.
  - move=> U ou; rewrite /total_scalar_function partial_function_total_preimage.
    apply: (@aer_contact_borel_sets _ fm).
    exact ((@borel_function_composition X Z target p f bp
      (@continuous_borel_function Z target f cf')) U ou).
have ae : measure_almost_everywhere mu [set x | `|f (p x)| <= b].
  apply: (@measure_almost_everywhere_mono R X _ hm setT _ _
    (measure_almost_everywhere_true hm)).
  by move=> x _; exact (bound _).
have [r hr] := @finite_measure_essentially_bounded_summable R X mu
  (fun x => f (p x)) b hm small b0 h ae.
by rewrite /A (radon_valueP hr).
Qed.

(** Source for [aer_contact_pull_mass]: blueprint ct:new-smoothing.
    The pullback of the constant one has integral equal to
    the mass of the original measure. *)
Lemma aer_contact_pull_mass : A mu (fun _ => 1) = fine (mu setT).
Proof.
have h := @constant_integral R X mu hm small 1.
rewrite mul1r in h; exact (radon_valueP h).
Qed.

(** Source for [aer_contact_pull_action]: blueprint ct:new-smoothing.
    The functional is bounded by the mass of the measure. *)
Theorem aer_contact_pull_action :
    @aer_contact_action R Z setT (A mu) (fine (mu setT)).
Proof.
constructor.
- exact (fine_ge0 (measure_nonnegative hm setT)).
- move=> f g cf cg.
  exact (radon_valueP (@real_total_integral_add R X _ hm _ _ _ _
    (@aer_contact_pull_test f cf) (@aer_contact_pull_test g cg))).
- move=> c f cf.
  exact (radon_valueP (@real_total_integral_scale R X _ hm _ _ c
    (@aer_contact_pull_test f cf))).
- move=> f e cf _ le.
  have hf := @aer_contact_pull_test f cf.
  rewrite ler_norml mulrC -mulNr; apply/andP; split.
  + apply: (@real_total_integral_le R X mu hm _ _ _ _
      (@constant_integral R X mu hm small (-e)) hf).
    move=> x; have h := le (p x) I; rewrite ler_norml in h; exact (andP h).1.
  + apply: (@real_total_integral_le R X mu hm _ _ _ _
      hf (@constant_integral R X mu hm small e)).
    move=> x; have h := le (p x) I; rewrite ler_norml in h; exact (andP h).2.
Qed.
End FiniteMeasures.

Section Signed.
Variable R : realType.
Variables X Z : metricType R.
Variable p : X -> Z.
Variables mu nu : set X -> \bar R.
Hypothesis cz : compact (@setT Z).
Hypothesis bp : is_borel_function p.
Hypothesis fm : @aer_contact_finite_measure R X mu.
Hypothesis fn : @aer_contact_finite_measure R X nu.

(** Source for [aer_contact_signed_action]: blueprint ct:new-smoothing.
    The sum of the two masses bounds the signed source. *)
Theorem aer_contact_signed_action :
    @aer_contact_action R Z setT (aer_contact_signed p mu nu)
      (fine (mu setT) + fine (nu setT)).
Proof.
have a := @aer_contact_pull_action R X Z p cz bp mu fm.
have b := @aer_contact_pull_action R X Z p cz bp nu fn.
have h := @aer_contact_difference_action R Z _ _ _ _ 1 a b ler01.
have eq : (fun f => aer_contact_pull p mu f - 1 * aer_contact_pull p nu f) =
    aer_contact_signed p mu nu.
  by apply: funext=> f; rewrite mul1r.
by rewrite eq mul1r in h.
Qed.

(** Source for [aer_contact_signed_one]: blueprint ct:new-smoothing.
    The action on constants is the signed total mass. *)
Lemma aer_contact_signed_one :
    aer_contact_signed p mu nu (fun _ => 1) = aer_contact_signed_mass mu nu.
Proof.
by rewrite /aer_contact_signed (@aer_contact_pull_mass R X Z p mu fm)
  (@aer_contact_pull_mass R X Z p nu fn).
Qed.
End Signed.
