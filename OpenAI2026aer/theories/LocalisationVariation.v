(** OpenAI (2026), Lemma 4.2. The hypothesis on the total
    variation and its application to continuous tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  RadonMeasureUP MeasureIntegralUP SummableRealFunctionUP
  MeasureIntegralUniqueness RadonCompactScalarIntegral FunctionLatticeUP
  CompactSupportFunctionUP CompactSupportFunctionLattice VectorVariationSupremum
  ExtendedRealBoundsUP MonotoneDaniellIntegralUP
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  TopologicalBorel BorelRegularMeasureUP RadonBorelRegularity MeasureIntegralGraphEquivalence
  FiniteDominatedNonnegativeIntegral.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import TotalVariation ContactProbability ContactAction ContactRadon.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section LocalisationVariation.
Variables (R : realType) (X : metricType R).
Local Notation line := (real_line_metric R).
Local Notation value := (@radon_value R X).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).
Local Notation one := (fun _ : X => (1 : R)).
Variables (A : (X -> R) -> R) (tau : set X -> \bar R) (C : R).
Local Notation B := (value tau).

Hypotheses (mt : is_measure tau) (rt : is_radon_measure tau).
Variable rho : set X -> \bar R.
Hypotheses (tv : aer_total_variation A rho)
  (dom : forall D, (rho D <= C%:E * tau D)%E).

(** Source for [aer_localisation_variation]: blueprint ct:localization.
    A positive constant in the inequality for sets gives the
    same constant in the inequality for integrals. *)
Theorem aer_localisation_variation (f : X -> R) :
  0 < C -> pos f -> value rho f <= C*B f.
Proof.
move=> cp pf.
have mr := aer_total_measure tv.
have rr := aer_total_radon tv.
have ht := radon_value_integral mt rt pf.1.
have hr := radon_value_integral mr rr pf.1.
pose F := fun x => ((f x)%:E : extended_real_line R).
have it : is_measure_integral tau (partial_function_total F) (B f)%:E.
  apply: (@measure_integral_graph_equivalent R X tau _ _ _ _ ht)=> x z.
  exact: real_total_integrand_graph.
have ir : is_measure_integral rho (partial_function_total F) (value rho f)%:E.
  apply: (@measure_integral_graph_equivalent R X rho _ _ _ _ hr)=> x z.
  exact: real_total_integrand_graph.
have fp x : (0 <= F x)%E by rewrite /F lee_fin; exact: pf.2.
have [v [iv [_ le]]] := @finite_dominated_nonnegative_integral R X tau rho
  mt mr (radon_borel_regular mt rt) F (B f) C cp
  (@borel_regular_borel_measurable R X rho mr (radon_borel_regular mr rr)) dom fp it.
by rewrite (measure_integral_unique iv ir) -EFinM lee_fin in le.
Qed.

(** Source for [aer_localisation_enlarge]: blueprint ct:localization.
    The enlarged constant can also be used for a zero source. *)
Lemma aer_localisation_enlarge (D : set X) :
  (rho D <= (1+C)%:E * tau D)%E.
Proof.
apply: (le_trans (dom D)).
by apply: (lee_wpmul2r (measure_nonnegative mt D)); rewrite lee_fin lerDr ler01.
Qed.
End LocalisationVariation.
