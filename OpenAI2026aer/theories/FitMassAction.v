(** OpenAI (2026), Lemma 7.1. Differentiating a family of mass tests *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasureSupportUP MeasureSupport RealMetricBackground CompactCarriedContinuousIntegral
  RadonMeasureUP MetricSubsetBackground RealCurveDerivativeUP SummableRealFunctionUP.
From OpenAI2026aer Require Import HeightAction RealIntegrals ContactAction ContactDerivative
  InwardCalculus.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMassAction.
Variables (R : realType) (X : metricType R).
Variables (mu : set X -> \bar R) (mass : R) (K : set X).
Hypotheses (hm : is_measure mu) (hr : is_radon_measure mu) (total : mu setT = mass%:E)
  (compactK : compact K) (carried : mu (~` K) = 0%E).
Local Notation line := (real_line_metric R).
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation one := (fun _ : X => (1:R)).
Local Notation act := (@aer_height_action R X X mu one id).


(** Source for [aer_fit_mass_value]: blueprint ce:fit.
    The scalar functional agrees with the integral of each
    continuous test on the compact carrier. *)
Lemma aer_fit_mass_value (f : X -> line) :
  continuous f -> int f (act f).
Proof.
move=> cf.
have [a integral] := @compact_carried_continuous_integral_exists R X mu hm hr mass total
  K compactK carried f cf.
have same : (fun x : X => one x * f (id x)) = f by apply: funext=> x; rewrite mul1r.
have eqn := @aer_height_action_value R X X mu one id f a.
rewrite same in eqn; by rewrite (eqn integral).
Qed.

(** Source for [aer_fit_mass_action]: blueprint ce:fit.
    The bound for the functional is the total mass.
    Its value is unaffected by changing the test off
    the carrier. *)
Theorem aer_fit_mass_action :
  @aer_contact_action R X K act (act one).
Proof.
apply: (@aer_height_action_bound R X X mu hm hr one id K).
- by move=> x; exact ler01.
- move=> x hx outside.
  have test := (measure_support_neighborhood_law (measure_support_specification mu) x).1 hx.
  have open0 := closed_openC (compact_closed (@metric_hausdorff R X) compactK).
  by case: (test _ open0 outside carried).
move=> f cf.
have same : (fun x : X => one x * f (id x)) = f by apply: funext=> x; rewrite mul1r.
by rewrite same; exact (aer_fit_mass_value cf).
Qed.

Local Notation D := (@has_real_curve_derivative R).
Variables (f g : X * line -> line).
Hypotheses (cf : continuous f) (cg : continuous g)
  (der : forall x u, D (fun v => f (x,v)) u (g (x,u))).

(** Source for [aer_fit_mass_change]: blueprint ce:fit.
    Two endpoint integrals can be compared using bounds
    for the differentiated integrals on the intervening
    closed interval. *)
Theorem aer_fit_mass_change (a b M : R) :
  a <= b ->
  (forall t, a <= t <= b -> exists y, int (fun x => g (x,t)) y /\ `|y| <= M) ->
  exists I J, [ /\ int (fun x => f (x,a)) I, int (fun x => f (x,b)) J &
    `|J-I| <= M*(b-a) ].
Proof.
move=> ab bd.
pose F t := act (fun x => f (x,t)).
have curve t (ht : a <= t <= b) : exists d, D F t d /\ `|d| <= M.
  have [y [iy le]] := bd t ht.
  have dv := @aer_contact_action_derivative R X K act (act one) aer_fit_mass_action f g t 1
    compactK cf cg ltr01 (fun x u _ _ => der x u).
  have int0 := aer_fit_mass_value (@aer_contact_fibre R X line g t cg).
  have same := EFin_inj (measure_integral_unique int0 iy).
  exists y; split=> //; by rewrite -same.
exists (F a), (F b); split.
- exact (aer_fit_mass_value (@aer_contact_fibre R X line f a cf)).
- exact (aer_fit_mass_value (@aer_contact_fibre R X line f b cf)).
rewrite ler_norml -mulNr; apply/andP; split.
- apply: (@aer_lower_slope R F a b (-M) ab)=> t ht.
  have [d [df le]] := curve t ht.
  rewrite ler_norml in le; exists d; exact (conj df (andP le).1).
apply: (@aer_upper_slope R F a b M ab)=> t ht.
have [d [df le]] := curve t ht.
rewrite ler_norml in le; exists d; exact (conj df (andP le).2).
Qed.
End FitMassAction.
