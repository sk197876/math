(** OpenAI (2026), proof of Proposition 4.3.
    Move a measure from a compact set of a chart to the
    compact set of representatives of a node. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricSubsetBackground
  CompactMetricSubset CompactMetricFiniteRadon SubtypeCompactHausdorff
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral MeasureScaleIntegral SummableRealFunctionUP
  MeasureIntegralUniqueness RadonMeasureUP RadonBorelRegularity
  MeasurePushforward ProperMapUP RadonProperPushforward
  RadonWeightedPushforwardIntegral OpenSubspaceMeasure
  SubspaceBorelRegularMeasure RestrictedIntegralIdentity
  PartialZeroExtension MeasureIntegralGraphEquivalence
  FunctionLatticeUP CompactSupportFunctionUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From OpenAI2026aer Require Import ContactProbability ContactRadon.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Trace.
Variables (R : realType) (X Z : metricType R).
Local Notation line := (real_line_metric R).
Variable B : set X.
Local Notation Y := [the metricType R of (@metric_subset R X B)].
Local Notation u := (fun z : Y => (val z : X)).
Variable i : Y -> Z.
Variable j : R.
Variable mu : set X -> \bar R.
Let trace := @open_subspace_measure R X B mu.

(** Source for [aer_contact_trace]: blueprint eq:ct:node-hypotheses.
    The measure is first restricted, then transported,
    with one common scalar factor for the chart. *)
Definition aer_contact_trace :=
  measure_scale j (measure_pushforward i trace).
Local Notation M := aer_contact_trace.

(** Source for [aer_contact_trace_total]: blueprint eq:ct:node-hypotheses.
    The total on the compact space is the mass of B. *)
Lemma aer_contact_trace_total : M setT = (j%:E * mu B)%E.
Proof.
have eq : u @` setT = B.
  apply/seteqP; split.
  - by move=> _ [z _ <-]; exact (set_valP z).
  by move=> x bx; exists (exist _ x (mem_set bx) : Y).
rewrite /M /trace /measure_scale /measure_pushforward preimage_setT.
by rewrite /open_subspace_measure eq.
Qed.

Hypotheses (cb : compact B) (nonempty : exists x, B x)
  (cz : compact (@setT Z)) (ci : continuous i) (jp : 0 < j)
  (mm : is_measure mu) (rm : is_radon_measure mu).
Let cy := @compact_metric_subset_whole R X B cb.
Let mt := @subspace_image_measure_laws R X B mu mm.
Let mp := @measure_pushforward_is_measure R Y Z i trace mt.

Local Lemma rt : is_radon_measure trace.
Proof.
have [x bx] := nonempty.
have br := @subspace_borel_regular_measure R X B mu mm (radon_borel_regular mm rm).
apply: (@compact_metric_finite_borel_radon R Y trace (exist _ x (mem_set bx))
  mt br cy).
apply: (le_lt_trans _ (radon_compact_finite rm cb)).
apply: (@measure_mono R X _ mm)=> _ [y _ <-]; exact (set_valP y).
Qed.

(** Source for [aer_contact_trace_laws]: blueprint eq:ct:node-hypotheses.
    The map need only be continuous on the compact region
    under consideration. *)
Theorem aer_contact_trace_laws :
    is_measure M /\ is_radon_measure M.
Proof.
split; first exact (measure_scale_is_measure mp jp).
have proper : is_proper_map i.
  move=> S cs; apply: subclosed_compact cy (subsetT _).
  apply: preimage_closed; last exact: compact_closed (@metric_hausdorff R Z) cs.
  by move=> y _; exact: ci.
have rp := @proper_continuous_radon_pushforward R Y Z trace mt rt i
  (@metric_hausdorff R Z) (compact_space_locally_compact cz) ci proper.
exact (measure_scale_radon mp rp jp).
Qed.

(** Source for [aer_contact_trace_match]: blueprint eq:ct:node-hypotheses
    and eq:ct:stopping-q. Equality of the tests on B suffices.
    Both integral identities retain the original value. *)
Theorem aer_contact_trace_match (f : X -> line) (g : Z -> line) :
    continuous f -> (forall z, g (i z) = f (u z)) ->
    let a := radon_value (measure_restrict mu B) f in
    is_measure_subset_integral mu B (real_total_integrand f) a%:E /\
    is_measure_integral M (real_total_integrand g) (j*a)%:E.
Proof.
move=> cf eq a.
have ft : continuous (fun z : Y => f (u z)).
  move=> z; exact (@continuous_comp Y X line u f z
    (@metric_subset_inclusion_continuous R X B z) (cf _)).
have t := radon_value_integral mt rt (aer_contact_test cy ft).
have p := (@real_total_pushforward_integral_iff R Y X trace mt u f t.1 _).1 t.
have same : measure_pushforward u trace = measure_restrict mu B :=
  @open_subspace_measure_pushforward R X B mu.
rewrite same in p.
have id : radon_value trace (fun z => f (u z)) = a by rewrite /a (radon_valueP p).
rewrite id in p t.
split.
- exact ((@restricted_integral_zero_extension_iff R X mu mm B _ _
    (@radon_compact_measurable R X mu mm rm B cb)).1 p).
have h : (fun z => g (i z)) = (fun z => f (u z)) by apply: funext.
rewrite -h in t.
rewrite EFinM; apply: (@measure_scale_integral R Z _ mp j jp).
exact ((@real_total_pushforward_integral_iff R Y Z trace mt i g t.1 _).1 t).
Qed.

(** Source for [aer_contact_trace_supported]: blueprint eq:ct:node-conclusion.
    If f vanishes off B the comparison uses the original
    measure on the chart. *)
Theorem aer_contact_trace_supported (f : X -> line) (g : Z -> line) :
    continuous f -> (forall z, g (i z) = f (u z)) ->
    (forall x, ~ B x -> f x = 0) ->
    radon_value M g = j*radon_value mu f.
Proof.
move=> cf eq off.
have [sub image] := @aer_contact_trace_match f g cf eq.
have id : is_measure_integral mu (real_total_integrand f)
    (radon_value (measure_restrict mu B) f)%:E.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ sub)=> x v.
  case: (pselect (B x))=> bx.
  - exact (@partial_function_zero_extension_on X _ 0%E B _ x v bx).
  by rewrite (@partial_function_zero_extension_off X _ 0%E B _ x v bx)
    real_total_integrand_graph (off x bx).
by rewrite (radon_valueP image) (radon_valueP id).
Qed.
End Trace.
