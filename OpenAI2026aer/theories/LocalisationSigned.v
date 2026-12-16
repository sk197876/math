(** OpenAI (2026), Lemma 4.2. The norm bound
    and linearity of the source on the compact space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  RadonMeasureUP MeasureIntegralUP SummableRealFunctionUP
  MeasureIntegralUniqueness RadonCompactScalarIntegral FunctionLatticeUP
  CompactSupportFunctionUP CompactSupportFunctionLattice VectorVariationSupremum
  ExtendedRealBoundsUP MonotoneDaniellIntegralUP DaniellIntegralUP DaniellSpaceCompactness
  FunctionLatticeSeminormUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import TotalVariation ContactProbability ContactAction ContactRadon
  LocalisationAction LocalisationVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section LocalisationSigned.
Variables (R : realType) (X : metricType R).
Local Notation line := (real_line_metric R).
Local Notation value := (@radon_value R X).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).
Local Notation one := (fun _ : X => (1 : R)).
Hypothesis cx : compact (@setT X).
Variables (A : (X -> R) -> R) (tau : set X -> \bar R) (C : R).
Local Notation B := (value tau).

Hypotheses (mt : is_measure tau) (rt : is_radon_measure tau).
Variable rho : set X -> \bar R.

(** Source for [aer_localisation_signed]: blueprint ct:localization,
    before eq:ct:localized-source. The bound on sets is used
    with the total variation of the signed source. *)
Theorem aer_localisation_signed :
  0 <= C -> is_daniell_integral K A -> aer_total_variation A rho ->
  (forall D, (rho D <= C%:E * tau D)%E) ->
  @aer_contact_action R X setT A ((1+C)*B one) /\
  forall f : X -> line, continuous f -> `|A f| <= (1+C)*B (fun x => `|f x|).
Proof.
move=> cp da tv le.
have cp' : 0 < 1+C by lra.
have first := @aer_localisation_enlarge R X tau C mt rho le.
have tests := @aer_localisation_domination R X cx A tau (1+C) rho tv
  (fun f => @aer_localisation_variation R X A tau (1+C) mt rt rho tv first f cp').
split; last exact tests.
have act := @aer_contact_radon_action R X cx tau mt rt.
have [ad sc] := daniell_compact_support_linear da.
constructor.
- exact (mulr_ge0 (ltW cp') (aer_contact_action_norm act)).
- move=> f g cf cg; exact (ad f g (aer_contact_test cx cf) (aer_contact_test cx cg)).
- move=> c f cf; exact (sc c f (aer_contact_test cx cf)).
move=> f e cf ep bound.
apply: (le_trans (tests f cf)).
rewrite -mulrA; apply: (ler_wpM2l (ltW cp')).
apply: (le_trans (ler_norm _)).
have cv : continuous (fun x => (`|f x| : line)).
  have norm : continuous (fun x : line => (`|x| : line)) := norm_continuous.
  move=> x; exact (@continuous_comp X line line f _ x (cf x) (norm _)).
apply: (@aer_contact_action_bound R X setT _ _ act _ e cv ep).
by move=> x _; rewrite ger0_norm ?normr_ge0 //; exact (bound _ I).
Qed.

(** Source for [aer_localisation_weighted]: blueprint ct:localization.
    The weight is between zero and one. Multiplying the test
    by this weight preserves the uniform bound. *)
Lemma aer_localisation_weighted (m : R) (w : X -> line) :
  @aer_contact_action R X setT A m -> continuous w ->
  (forall x, 0 <= w x <= 1) ->
  @aer_contact_action R X setT (fun f => A (fun x => w x*f x)) m.
Proof.
move=> act cw range.
have prod (f : X -> line) (cf : continuous f) :
    continuous (fun x => (w x*f x : line)).
  move=> x; exact (@continuousM R X w f x (cw x) (cf x)).
constructor; first exact (aer_contact_action_norm act).
- move=> f g cf cg.
  rewrite -(@aer_contact_action_add R X setT _ _ act _ _ (prod f cf) (prod g cg)).
  by congr (A _); apply: funext=> x; rewrite mulrDr.
- move=> c f cf.
  rewrite -(@aer_contact_action_scale R X setT _ _ act c _ (prod f cf)).
  by congr (A _); apply: funext=> x; rewrite mulrCA.
move=> f e cf ep bound.
apply: (@aer_contact_action_bound R X setT _ _ act _ e (prod f cf) ep).
move=> x ux; have [lo hi] := andP (range x).
rewrite normrM (ger0_norm lo).
have h := ler_wpM2r (normr_ge0 (f x)) hi; rewrite mul1r in h.
exact (le_trans h (bound x ux)).
Qed.
End LocalisationSigned.
