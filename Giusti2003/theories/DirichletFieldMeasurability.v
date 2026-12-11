(** Giusti (2003), section 10.4, equation (10.61), p. 369.
    Measurability of the vector-valued solution, its gradient,
    and their approximation errors follows from their coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric NormMetricScaleContinuity
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness
  PartialFunctionBasic MeasureUP MeasurableFunctionUP MeasurableTotalBasic
  BorelFunctionBasic MeasurableNormedFunctionUP MeasurableNormedBasic
  MeasurableTotalNormedArithmetic SeparableTargetNormedMeasurability
  TotalScalarLpUP VectorDaniellHypotheses.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletFieldMeasurability.
Variables (R : realType) (X : choiceType) (V : lmodType R) (I : finType).
Variable dot : V -> V -> R.
Hypothesis hDot : is_inner_product dot.
Local Notation N := (inner_norm hDot).
Local Notation G := (inner_norm_real_norm hDot).
Local Notation E := (inner_metric_space hDot).
Local Notation T := (real_norm_metric_space G).
Local Notation S := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Hypothesis hSep : is_separable_normed_space G.
Local Notation MN f := (is_measurable_normed_function mu (partial_function_total (f : X -> T))).
Variable a : I -> X -> R^o.
Variable b : I -> V.

Theorem giusti_10_61_finite_coordinate_field_measurable :
  (forall i, is_measure_measurable_function mu (total_scalar_function (a i))) ->
  is_measure_measurable_function mu (partial_function_total (fun x => (\sum_(i : I) (a i x)*:b i : E))).
Proof.
move=> ha.
have [D [hCount hDense]] := hSep.
have hTerm i : MN (fun x => (a i x)*:b i).
  apply: (@separable_target_measurable_normed R X V N G D mu hm _ hCount hDense).
  apply: (@measurable_total_borel_postcomposition R X S T mu hm (a i) (fun c => c*:b i) (ha i)).
  apply: continuous_borel_function.
  apply: (@metric_fixed_lipschitz_continuous R S T _ (N (b i)) (inner_norm_nonnegative hDot _))=> x y.
  rewrite real_norm_metric_distanceE real_norm_metric_distanceE -scalerBl inner_normZ.
  by rewrite mulrC.
have hSum (s : seq I) : MN (fun x => \sum_(i <- s) (a i x)*:b i).
  elim: s=> [|i s hRec].
  - have e : (fun x : X => (\sum_(j <- [::]) (a j x)*:b j : T)) = fun _ => 0.
      by apply: funext=> x; rewrite big_nil.
    rewrite e; exact: (@measurable_normed_total_constant R X V N G mu hm 0).
  have e : (fun x : X => (\sum_(j <- i::s) (a j x)*:b j : T)) =
      fun x => (a i x)*:b i+\sum_(j <- s) (a j x)*:b j.
    by apply: funext=> x; rewrite big_cons.
  rewrite e; exact: (@measurable_normed_total_add R X V N G mu hm _ _ (hTerm i) hRec).
have hId : continuous (fun x : T => (x : E)).
  apply: (@metric_fixed_lipschitz_continuous R T E _ 1 ler01)=> x y.
  by rewrite inner_metric_distanceE real_norm_metric_distanceE mul1r.
exact: (@measurable_total_borel_postcomposition R X T E mu hm _ _ (hSum (index_enum I)).1
  (continuous_borel_function hId)).
Qed.
End DirichletFieldMeasurability.
