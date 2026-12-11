(** Federer (1969), 4.1.28, p. 386:
    use the full original L1 carrier for
    integer density series whose carriers have no
    common compact bound. Its finite prefixes keep
    their exact pointwise values and L1 distance. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  PartialFunctionUP PartialFunctionBasic PartialNormedArithmetic
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableNormedFunctionUP
  MeasurableNormedDifference MeasureLpNorm MeasureLpNormAlmostEquality
  MeasureLpConvergence SummableFieldSealed SummableFieldLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section FullLonePrefix.
Variable R : realType.
Variable X : topologicalType.
Variable V : lmodType R.
Variable N : V -> R.
Variable hN : is_real_norm N.
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Local Notation W := (@SummableField.space R X V N hN mu hMu).
Local Notation value := (@summable_field_value R X V N hN mu hMu).
Local Notation size := (@summable_field_size R X V N hN mu hMu).

(** Source for [full_summable_field_value_zero]: the zero
    L1 prefix has its original zero values,
    supporting 4.1.28, p. 386. *)
Lemma full_summable_field_value_zero : value 0=(fun _ => 0).
Proof. by rewrite /summable_field_value !linear0. Qed.

(** Source for [full_summable_field_value_subtract]: subtraction
    retains every original total representative value,
    supporting 4.1.28, p. 386. *)
Lemma full_summable_field_value_subtract (u v : W) :
  value (u-v)=(fun x => value u x-value v x).
Proof. by rewrite /summable_field_value !linearB. Qed.

(** Source for [full_summable_field_value_prefix]: every finite
    density prefix is the actual pointwise vector
    sum, including the empty prefix, 4.1.28, p. 386. *)
Lemma full_summable_field_value_prefix (u : nat -> W) k x :
  value (\sum_(i<k) u i) x=\sum_(i<k) value (u i) x.
Proof.
elim: k=> [|k ih]; first by rewrite !big_ord0 full_summable_field_value_zero.
by rewrite !big_ord_recr /= summable_field_value_add /= ih.
Qed.

(** Source for [full_summable_field_distance]: the raw full
    L1 carrier has the original L1 pseudodistance,
    with no quotient or compact carrier introduced,
    supporting 4.1.28, p. 386. *)
Lemma full_summable_field_distance (u v : W) :
  measure_lp_distance mu N 1 (partial_function_total (value u))
    (partial_function_total (value v))=(size (u-v))%:E.
Proof.
have hU := @summable_field_measurable R X V N hN mu hMu u.
have hV := @summable_field_measurable R X V N hN mu hMu v.
have hD := @measurable_normed_function_subtract R X V N hN mu hMu
  (partial_function_total (value u)) (partial_function_total (value v)) hU hV.
have hW := @summable_field_measurable R X V N hN mu hMu (u-v).
have hEqual : measure_almost_equal mu
    (partial_vector_subtract (partial_function_total (value u)) (partial_function_total (value v)))
    (partial_function_total (value (u-v))).
  apply: (measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=> x _.
  exists (value u x-value v x); split.
  - apply/partial_vector_subtract_graph; exists (value u x),(value v x); by split=> //; split.
  - by rewrite full_summable_field_value_subtract.
rewrite /measure_lp_distance
  (@measure_lp_norm_almost_equal R X V N hN mu hMu 1 _ _ (lexx 1) hD.1 hW.1 hEqual).
exact: esym (@summable_field_size_exact R X V N hN mu hMu (u-v)).
Qed.
End FullLonePrefix.
