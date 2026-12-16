(** Kolasiński, Lemmas 9.17 and 9.19. Use the actual derivative
    wherever it exists. Assign zero on the exceptional set in
    the total representative used in the elliptic integrals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts Hom
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric NormMetricScaleContinuity
  NormDifferentialUP NormDifferential NormDifferentialLipschitzBound CurrentMapDifferential
  EuclideanHomOperator EuclideanHomCompositionBound HomSpaceTopology EuclideanWholeDifferentialMeasurable
  FiniteCoordinates EuclideanLebesgueDimensions LipschitzUP LipschitzBasic MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableAlmostModification PartialFunctionUP PartialFunctionBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayActualLipschitzGradient.
Variables (R : realType) (m k : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E k)).
Local Notation W := (inner_metric_space (@euclidean_hom_inner_productP R m k)).
Local Notation T := (real_norm_metric_space (@euclidean_operator_norm_is_norm R m k)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variable f : X m -> X k.
Local Notation actual := (@current_map_differential R m k setT f).
Local Notation partial := (norm_differential (GN m) (GN k) setT f).
Local Notation has x D := (has_norm_differential (N m) (N k) setT f x D).

Definition mk2_9_19_total_lipschitz_gradient (x : X m) : H :=
  if pselect (norm_differentiable_at (N m) (N k) setT f x) then actual x else 0.

Theorem mk2_9_19_lipschitz_gradient_data (L : R) :
  is_metric_lipschitz_bound setT f L ->
  let D := mk2_9_19_total_lipschitz_gradient in
  is_measure_measurable_function Leb (partial_function_total (fun x => (D x : W))) /\
  (forall x u, has x u -> D x=u) /\ measure_almost_everywhere Leb [set x | has x (D x)] /\
  (forall x, euclidean_operator_norm (D x) <= L).
Proof.
move=> lip D.
have agreed x u : has x u -> D x=u.
  move=> du; rewrite /D /mk2_9_19_total_lipschitz_gradient; case: pselect=> ok.
  - exact: current_map_differential_unique du.
  by exfalso; apply: ok; exists u.
have op_partial := euclidean_whole_differential_measurable (metric_lipschitz_of_bound lip).
have LM := euclidean_lebesgue_is_measure R m.
have almost := measurable_function_domain op_partial.
have identity_cont : continuous (fun F : T => (F : W)).
  apply: (@metric_fixed_lipschitz_continuous R T W (fun F : T => (F : W)) (Num.sqrt (m%:R:R)) (sqrtr_ge0 _)).
  by move=> F G; rewrite real_norm_metric_distanceE inner_metric_distanceE;
    exact: euclidean_hilbert_le_dimension_operator_norm.
have hilbert_partial : @is_measure_measurable_function R (X m) W Leb partial.
  constructor; first exact almost.
  move=> V open_V.
  have preopen := (@continuousP T W (fun F : T => (F : W))).1 identity_cont V open_V.
  exact: (measurable_function_open_preimage op_partial preopen).
have equals : measure_almost_equal Leb partial (partial_function_total (fun x => (D x : W))).
  apply: (measure_almost_everywhere_mono LM _ almost)=> x [u hu].
  exists u; split; first exact hu.
  exact: agreed x u ((norm_differential_graph (GN m) (GN k) setT f x u).1 hu).
split.
  exact: (@measurable_function_almost_equal R (X m) W Leb LM _ _ hilbert_partial equals).
split; first exact agreed.
split.
  apply: (measure_almost_everywhere_mono LM _ almost)=> x [u hu].
  have diff := (norm_differential_graph (GN m) (GN k) setT f x u).1 hu.
  change (has x (D x)).
  by rewrite (agreed x u diff).
move=> x; rewrite /D /mk2_9_19_total_lipschitz_gradient; case: pselect=> [[u du]|outside].
- rewrite (current_map_differential_unique du).
  apply: (@hom_operator_norm_least R (E m) (E k) _ _ (IP m) (IP k) m _ (@coordinate_basisP R m) u L lip.1).
  apply: (@norm_differential_global_lipschitz_bound R (E m) (E k) (N m) (N k) (GN m) (GN k) f x u L du).
  move=> y z; exact: lip.2 y z Logic.I Logic.I.
apply: (@hom_operator_norm_least R (E m) (E k) _ _ (IP m) (IP k) m _ (@coordinate_basisP R m) 0 L lip.1).
by move=> v; rewrite hom_zeroE inner_norm0; exact: mulr_ge0 (lip.1) (inner_norm_nonnegative _ _).
Qed.

End DecayActualLipschitzGradient.
