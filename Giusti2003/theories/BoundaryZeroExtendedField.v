(** Giusti (2003), Proposition 10.1 and Theorem 10.3. Extend
    the fields from an interior neighbourhood by zero when
    applying the fixed-step quotient estimate to compact tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import InnerProductUP InnerMetric InnerNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  RestrictedFunctionMeasurability MeasurableGraphEquivalence
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  RestrictedTotalLone SummableRealFunctionUP TotalScalarCutoff.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryZeroExtendedField.
Variables (R : realType) (E : choiceType) (Y : lmodType R).
Variable dot : Y -> Y -> R.
Hypothesis hY : is_inner_product dot.
Local Notation NY := (inner_norm hY).
Local Notation T := (inner_metric_space hY).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable A : set E.
Hypothesis hA : measure_measurable mu A.
Local Notation nu := (measure_restrict mu A).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma f := (is_measure_measurable_function gamma (partial_function_total (f : E -> T))).

Definition giusti_10_1_zero_field (f : E -> Y) x :=
  if pselect (A x) then f x else 0.

Local Notation cut := giusti_10_1_zero_field.

Lemma giusti_10_1_zero_field_on f x : A x -> cut f x=f x.
Proof. by rewrite /giusti_10_1_zero_field; case: pselect. Qed.

Lemma giusti_10_1_zero_field_off f x : ~ A x -> cut f x=0.
Proof. by rewrite /giusti_10_1_zero_field; case: pselect. Qed.

Lemma giusti_10_1_zero_field_difference f g :
  cut (fun x => f x-g x) = fun x => cut f x-cut g x.
Proof.
apply: funext=> x; case: (pselect (A x))=> hx.
- by rewrite !giusti_10_1_zero_field_on.
by rewrite !giusti_10_1_zero_field_off // subrr.
Qed.

Theorem giusti_10_1_zero_field_square_moment (f : E -> Y) a :
  M nu f -> I nu (fun x => (NY (f x))^+2) a ->
  M mu (cut f) /\ I mu (fun x => (NY (cut f x))^+2) a.
Proof.
move=> hf ha.
have hExt := @restricted_measurable_zero_extension R E T mu hm 0 A (partial_function_total f) hA hf.
split.
- apply: (@measurable_function_graph_equivalent R E T mu _ _ _ hExt)=> x y.
  case: (pselect (A x))=> hx.
  - rewrite (partial_function_zero_extension_on 0 (partial_function_total f) y hx).
    change (f x=y <-> cut f x=y).
    by rewrite giusti_10_1_zero_field_on.
  rewrite (partial_function_zero_extension_off 0 (partial_function_total f) y hx).
  change (y=0 <-> cut f x=y).
  by rewrite giusti_10_1_zero_field_off //; split; symmetry.
have eSq : total_scalar_cutoff A (fun x => (NY (f x))^+2) = fun x => (NY (cut f x))^+2.
  apply: funext=> x; case: (pselect (A x))=> hx.
  - by rewrite total_scalar_cutoff_on // giusti_10_1_zero_field_on.
  by rewrite total_scalar_cutoff_off // giusti_10_1_zero_field_off // inner_norm0 expr0n.
have h := (@restricted_real_integral_cutoff_iff R E mu hm A (fun x => (NY (f x))^+2) a%:E hA).1 ha.
by rewrite eSq in h.
Qed.
End BoundaryZeroExtendedField.
