(** OpenAI (2026), Lemma 4.2. Estimate for the commutator
    of multiplication by the weight and convolution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  RadonMeasureUP MeasureIntegralUP SummableRealFunctionUP
  MeasureIntegralUniqueness RadonCompactScalarIntegral FunctionLatticeUP
  CompactSupportFunctionUP CompactSupportFunctionLattice VectorVariationSupremum
  ExtendedRealBoundsUP MonotoneDaniellIntegralUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import TotalVariation ContactProbability ContactAction ContactRadon.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section LocalisationAction.
Variables (R : realType) (X : metricType R).
Local Notation line := (real_line_metric R).
Local Notation value := (@radon_value R X).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).
Local Notation one := (fun _ : X => (1 : R)).
Hypothesis cx : compact (@setT X).
Variables (A : (X -> R) -> R) (tau : set X -> \bar R) (C : R).
Local Notation B := (value tau).

(** Source for [aer_localisation_domination]: blueprint ct:localization.
    Apply the hypothesis on the variation to the modulus of
    a continuous test on the compact set of representatives. *)
Lemma aer_localisation_domination (rho : set X -> \bar R) :
  aer_total_variation A rho ->
  (forall f, pos f -> value rho f <= C*B f) ->
  forall f : X -> line, continuous f -> `|A f| <= C * B (fun x => `|f x|).
Proof.
move=> tv bound f cf.
have kf := aer_contact_test cx cf.
have cn : continuous (fun x : X => (`|f x| : line)).
  have norm : continuous (fun y : line => (`|y| : line)) := norm_continuous.
  move=> x; exact (@continuous_comp X line line f _ x (cf x) (norm _)).
have pf : pos (fun x => `|f x|).
  split; first exact (aer_contact_test cx cn).
  by move=> x; rewrite normr_ge0.
have [r [ri sr]] := aer_total_supremum tv pf.
apply: (le_trans _ (bound _ pf)).
rewrite (radon_valueP ri) -lee_fin.
apply: (extended_real_supremum_upper sr).
by exists f; split=> //; split=> // x; exact (lexx _).
Qed.

Variables (m : R).
Hypotheses (act : @aer_contact_action R X setT A m)
  (mt : is_measure tau) (rt : is_radon_measure tau)
  (dom : forall f : X -> line, continuous f -> `|A f| <= C * B (fun x => `|f x|)).

(** Source for [aer_localisation_commutator]: blueprint
    eq:ct:localized-source. The first term is proportional to the
    convolution of tau, the second to its total mass. *)
Theorem aer_localisation_commutator (w k : X -> line) (q e h : R) :
  continuous w -> continuous k -> (forall x, 0 <= k x) ->
  (forall x, C* `|w x-q|*k x <= e*k x + h) ->
  `|A (fun x => w x*k x) - q*A k| <= e*B k + h*B one.
Proof.
move=> cw ck pk le.
pose f (x : X) := w x*k x.
pose g (x : X) := q*k x.
pose u (x : X) := f x - g x.
pose v (x : X) := `|u x|.
have cf : continuous (f : X -> line).
  move=> x; exact (@continuousM R X w k x (cw x) (ck x)).
have cg : continuous (g : X -> line).
  move=> x; exact (@continuousM R X (fun _ => q) k x (@cst_continuous X line q x) (ck x)).
have cu : continuous (u : X -> line).
  move=> x; exact (@continuousB R R^o X f g x (cf x) (cg x)).
have cv : continuous (v : X -> line).
  have norm : continuous (fun y : line => (`|y| : line)) := norm_continuous.
  move=> x; exact (@continuous_comp X line line u _ x (cu x) (norm _)).
have err := @dom u cu.
rewrite /u (@aer_contact_action_sub R X setT A m act f g cf cg)
  /g (@aer_contact_action_scale R X setT A m act q k ck) in err.
apply: (le_trans err).
change (is_true (C * B v <= e*B k + h*B one)).
have b := @aer_contact_radon_action R X cx tau mt rt.
have c1 : continuous (one : X -> line) := @cst_continuous X line 1.
have scale a (t : X -> line) (ct : continuous t) :
    continuous (fun x : X => (a * t x : line)).
  move=> x; exact (@continuousM R X (fun _ => a) t x (@cst_continuous X line a x) (ct x)).
have sum : continuous (fun x : X => (e*k x + h*one x : line)).
  move=> x; exact (@continuousD R R^o X _ _ x (scale e k ck x) (scale h one c1 x)).
rewrite -(@aer_contact_action_scale R X setT _ _ b C v cv)
  -(@aer_contact_action_scale R X setT _ _ b e k ck)
  -(@aer_contact_action_scale R X setT _ _ b h one c1)
  -(@aer_contact_action_add R X setT _ _ b _ _ (scale e k ck) (scale h one c1)).
apply: (monotone_daniell_integral_monotone (radon_value_daniell mt rt)
  (aer_contact_test cx (scale C v cv)) (aer_contact_test cx sum)).
by move=> x; rewrite /v /u /f /g -mulrBl normrM (ger0_norm (pk x)) mulrA mulr1.
Qed.
End LocalisationAction.
