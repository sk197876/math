(** OpenAI (2026), Proposition 4.3. Integration of bounds for the
    localised Gaussian and its two error terms. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  RadonMeasureUP MeasureIntegralUP SummableRealFunctionUP
  MeasureIntegralUniqueness RadonCompactScalarIntegral FunctionLatticeUP
  CompactSupportFunctionUP CompactSupportFunctionLattice VectorVariationSupremum
  ExtendedRealBoundsUP MonotoneDaniellIntegralUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import TotalVariation ContactProbability ContactAction ContactRadon
  LocalisationAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section NearHitIntegration.
Variables (R : realType) (X : metricType R).
Local Notation line := (real_line_metric R).
Variable tau : set X -> \bar R.
Hypotheses (cx : compact (@setT X)) (mt : is_measure tau) (rt : is_radon_measure tau).
Local Notation B := (radon_value tau).
Local Notation one := (fun _ : X => (1 : R)).
Let act := @aer_contact_radon_action R X cx tau mt rt.
Let c1 := @cst_continuous X line 1.

(** Source for [aer_near_hit_affine]: blueprint
    eq:ct:nearhit-bank. The constant term is charged to
    the total mass on the representatives. *)
Lemma aer_near_hit_affine (f g : X -> line) (a b : R) :
  continuous f -> continuous g ->
  (forall y, f y <= a*g y+b) -> B f <= a*B g + b*B one.
Proof.
move=> cf cg le.
have scale u (h : X -> line) (ch : continuous h) :
    continuous (fun y : X => (u*h y : line)).
  move=> y; exact (@continuousM R X (fun _ => u) h y (@cst_continuous X line u y) (ch y)).
have sum : continuous (fun y : X => (a*g y + b*one y : line)).
  move=> y; exact (@continuousD R R^o X _ _ y (scale a g cg y) (scale b one c1 y)).
rewrite -(@aer_contact_action_scale R X setT _ _ act a g cg)
  -(@aer_contact_action_scale R X setT _ _ act b one c1)
  -(@aer_contact_action_add R X setT _ _ act _ _ (scale a g cg) (scale b one c1)).
apply: (monotone_daniell_integral_monotone (radon_value_daniell mt rt)
  (aer_contact_test cx cf) (aer_contact_test cx sum)).
by move=> y; rewrite mulr1.
Qed.

(** Source for [aer_near_hit_constant]: blueprint
    eq:ct:nearhit-bank, the term containing the spatial
    differential of the cut-off. *)
Lemma aer_near_hit_constant (f : X -> line) (b : R) :
  continuous f -> (forall y, f y <= b) -> B f <= b*B one.
Proof.
move=> cf high.
have le : forall y, f y <= 0*one y+b by move=> y; rewrite mul0r add0r.
by have := aer_near_hit_affine cf c1 le; rewrite mul0r add0r.
Qed.
End NearHitIntegration.
