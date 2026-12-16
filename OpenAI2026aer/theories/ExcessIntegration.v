(** OpenAI (2026), Lemma 5.2. Positive tests on the cell. *)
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

Section ExcessIntegration.
Variables (R : realType) (X : metricType R).
Local Notation line := (real_line_metric R).
Variable tau : set X -> \bar R.
Hypotheses (cx : compact (@setT X)) (mt : is_measure tau) (rt : is_radon_measure tau).
Local Notation B := (radon_value tau).
Local Notation one := (fun _ : X => (1 : R)).
Let act := @aer_contact_radon_action R X cx tau mt rt.
Let c1 := @cst_continuous X line 1.

(** Source for [aer_excess_pair]: blueprint eq:ex:bank.
    Compare with tests at two different scales on the cell. *)
Lemma aer_excess_pair (f g v : X -> line) (a b : R) :
  continuous f -> continuous g -> continuous v ->
  (forall y, f y <= a*g y+b*v y) -> B f <= a*B g + b*B v.
Proof.
move=> cf cg cv le.
have scale u (h : X -> line) (ch : continuous h) :
    continuous (fun y : X => (u*h y : line)).
  move=> y; exact (@continuousM R X (fun _ => u) h y (@cst_continuous X line u y) (ch y)).
have sum : continuous (fun y : X => (a*g y + b*v y : line)).
  move=> y; exact (@continuousD R R^o X _ _ y (scale a g cg y) (scale b v cv y)).
rewrite -(@aer_contact_action_scale R X setT _ _ act a g cg)
  -(@aer_contact_action_scale R X setT _ _ act b v cv)
  -(@aer_contact_action_add R X setT _ _ act _ _ (scale a g cg) (scale b v cv)).
apply: (monotone_daniell_integral_monotone (radon_value_daniell mt rt)
  (aer_contact_test cx cf) (aer_contact_test cx sum)).
exact le.
Qed.

(** Source for [aer_excess_linear]: blueprint eq:ex:bank. *)
Lemma aer_excess_linear (f g : X -> line) (a : R) :
    continuous f -> continuous g ->
    (forall y, f y <= a*g y) -> B f <= a*B g.
Proof.
move=> cf cg bound.
have le := @aer_excess_pair f g one a 0 cf cg c1
  (fun y => ltac:(by rewrite mul0r addr0; exact (bound _))).
by rewrite mul0r addr0 in le.
Qed.

(** Source for [aer_excess_absolute]: blueprint eq:ex:derivatives.
    The charge itself can serve as the dominated functional. *)
Lemma aer_excess_absolute (f : X -> line) :
    continuous f -> `|B f| <= 1 * B (fun x => `|f x|).
Proof.
move=> cf.
have ca : continuous (fun x => (`|f x| : line)).
  have norm : continuous (fun x : line => (`|x| : line)) := norm_continuous.
  move=> x; exact (@continuous_comp X line line f _ x (cf x) (norm _)).
rewrite mul1r ler_norml; apply/andP; split.
- rewrite -mulN1r.
  rewrite -(@aer_contact_action_scale R X setT _ _ act (-1) _ ca).
  have cn : continuous (fun x => (-1* `|f x| : line)).
    move=> x; exact (@continuousM R X (fun _ => -1) _ x
      (@cst_continuous X line (-1) x) (ca x)).
  apply: (monotone_daniell_integral_monotone (radon_value_daniell mt rt)
    (aer_contact_test cx cn) (aer_contact_test cx cf))=> x.
  by rewrite mulN1r lerNl -[leRHS]normrN; exact (ler_norm _).
apply: (monotone_daniell_integral_monotone (radon_value_daniell mt rt)
  (aer_contact_test cx cf) (aer_contact_test cx ca))=> x.
exact (ler_norm _).
Qed.
End ExcessIntegration.
