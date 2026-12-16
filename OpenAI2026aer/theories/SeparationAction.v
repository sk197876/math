(** OpenAI (2026), Proposition 4.3. Summing the normalised tests
    in the Gaussian cells. *)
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
  ContactActionAlgebra InwardSignedWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationAction.
Variables (R : realType) (X : metricType R).
Local Notation line := (real_line_metric R).
Variables (A : (X -> R) -> R) (b : R).
Hypothesis act : @aer_contact_action R X setT A b.
Variables (n : nat) (w : 'I_n -> X -> R) (c B : 'I_n -> R).
Local Notation P y := (\sum_i c i * w i y).
Hypothesis cw : forall i, continuous (w i : X -> line).

(** Source for [aer_cell_action_sum]: blueprint eq:ct:gaussian-cells.
    The weights include the fixed normalisation and the
    Gaussian at the centre of the cell. *)
Lemma aer_cell_action_sum :
  continuous (fun y => (P y : line)) /\
  A (fun y => P y) = \sum_i c i * A (w i).
Proof.
pose f (i : 'I_n) (y : X) := c i * w i y.
have cf i : continuous (f i : X -> line).
  move=> y; exact (@continuousM R X (fun _ => c i) (w i) y
    (@cst_continuous X line (c i) y) (@cw i y)).
split.
- change (continuous (fun y : X => (\sum_i f i y : R^o))).
  apply: continuous_big; first exact: add_continuous.
  by move=> i _; exact (cf i).
rewrite (@aer_contact_action_sum R X setT A b act n f cf).
by apply: eq_bigr=> i _; exact (@aer_contact_action_scale R X setT A b act _ _ (@cw i)).
Qed.

(** Source for [aer_cell_action]: blueprint eq:ct:cell-sum
    and eq:ct:child-contact-bound. The bound h on the part
    outside the union is multiplied by the norm of the
    signed functional. *)
Theorem aer_cell_action (f : X -> line) (p h : R) :
  continuous f -> 0 <= h ->
  (forall y, `|f y - P y| <= h) ->
  (forall i, 0 <= c i) -> (forall i, A (w i) <= p*B i) ->
  A f <= p*(\sum_i c i*B i) + b*h.
Proof.
move=> cf hn err cn high.
have [cp eqn] := aer_cell_action_sum.
have diff : continuous (fun y : X => (f y-P y : line)).
  move=> y; exact (@continuousB R R^o X f _ y (cf y) (cp y)).
have le := @aer_contact_action_bound R X setT _ _ act _ h diff hn (fun y _ => err y).
rewrite (@aer_contact_action_sub R X setT _ _ act _ _ cf cp) eqn in le.
rewrite -lerBlDr.
have gap := le_trans (ler_norm _) le.
rewrite lerBlDr [leRHS]addrC -lerBlDr in gap.
apply: (le_trans gap).
rewrite mulr_sumr; apply: ler_sum=> i _.
by rewrite [leRHS]mulrCA; exact (ler_wpM2l (cn i) (high i)).
Qed.
End SeparationAction.
