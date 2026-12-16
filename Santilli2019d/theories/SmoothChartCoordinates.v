(** Santilli (2019), Remark 2.10 and Theorem 2.11, pp. 1021–1022.
    On each smooth chart, the coordinate values of a recognised
    Taylor polynomial are continuous evaluations of its actual
    higher differential. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerOwnNormTopology
  HilbertFormCompactness RealNormUP NormMetric Hom HomeomorphismUP FiniteCoordinates
  EuclideanLebesgueDimensions MeasureUP MeasurableFunctionUP PartialFunctionBasic ContinuousDerivativeMeasurable
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearSealed ContinuousMultilinearEvaluationBound
  NormClassOneUP NormClassZeroTopology NormBoundedLinearTopology NormClassHigherUP NormClassHigherFields
  NormHigherDifferentialUP NormHigherDifferentialUnique NormHigherSymmetricFormUP
  SymmetricMultiIndices SymmetricIndexBounds SymmetricMonomialTuples PolynomialFunctions PolynomialTaylor.
From Santilli2019d Require Import CoordinateTaylorJet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section SmoothChartCoordinates.
Variables (R : realType) (m l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E := (R_n R m).
Local Notation F := (R_n R l).
Local Notation X := (inner_metric_space (IP m)).
Local Notation Y := (inner_metric_space (IP l)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation M := (symmetric_multi_index m).
Local Notation degree := (@symmetric_multi_degree m).
Local Notation Poly := (PolynomialFunction E F).
Local Notation Z i := (@ContinuousMultilinear.space R i E F (N m) (N l) (hN m) (hN l)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E F (N m) (N l) (hN m) (hN l)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E F (N m) (N l) (hN m) (hN l)).
Local Notation hZ i := (ContinuousMultilinear.laws i (hN m) (hN l)).
Local Notation HC f k := (norm_class_higher (N m) (N l) (fun i => ev i) (fun i => ZN i) setT f k).
Local Notation L := (@euclidean_lebesgue_measure R m).

Lemma santilli_smooth_value_measurable (g : X -> Y) (k : nat) :
  HC g k -> is_measure_measurable_function L (partial_function_total g).
Proof.
move=> smooth.
have source := homeomorphism_continuous (inner_own_norm_homeomorphism (IP m)).
have target := homeomorphism_inverse_continuous (inner_own_norm_homeomorphism (IP l)).
have continuous_g : continuous (g : X -> Y).
  move=> x.
  have at_x := @norm_class_zero_continuous_at R E F (N m) (N l) (hN m) (hN l) setT g x smooth.1 I.
  exact: continuous_comp (continuous_comp (source x) at_x) (target (g x)).
exact: (@continuous_map_measure_measurable R X Y L g (euclidean_lebesgue_is_measure R m)
  (euclidean_lebesgue_borel_regular R m) continuous_g).
Qed.

Theorem santilli_2_10_smooth_coordinate_fields (g : X -> Y) (k : nat) :
  HC g k -> exists d : M -> X -> Y,
    (forall b, (degree b <= k)%N -> is_measure_measurable_function L (partial_function_total (d b))) /\
    forall b x P, (degree b <= k)%N ->
      is_norm_higher_differential_form (N m) (fun i => ev i) (fun i => ZN i) setT g (degree b) x
        (polynomial_taylor_coefficient P (degree b) x) ->
      d b x = santilli_taylor_coordinate P x b.
Proof.
move=> smooth.
have [D [derivative continuous_D]] := @norm_class_higher_fields R E F (N m) (N l) (hN m) (hN l)
  (fun i => Z i) (fun i => ev i) (fun i => ZN i) (fun i => hZ i) setT g k smooth.
pose t (b : M) := symmetric_monomial_tuple (@coordinate_basis R m) (symmetric_indices_bound
  (Sub b (introT eqP (erefl (degree b))) : symmetric_degree_indices m (degree b))).
pose u (b : M) := [ffun j : 'I_(degree b) => tnth (t b) j].
pose d (b : M) (x : X) : Y := ev (degree b) (u b) (D (degree b) x).
exists d; split.
- move=> b bk.
  pose norm_Z := continuous_multilinear_norm_is_norm (hN l) (hZ (degree b)).
  have on_field := @norm_class_zero_continuous_at R E (Z (degree b)) (N m) (ZN (degree b)) (hN m) norm_Z
    setT (D (degree b)).
  have on_eval := @norm_bounded_linear_continuous R (Z (degree b)) F (ZN (degree b)) (N l) norm_Z (hN l)
    (ev (degree b) (u b)) (continuous_multilinear_evaluation_bounded (hN m) (hZ (degree b)) (u b)).
  have source := homeomorphism_continuous (inner_own_norm_homeomorphism (IP m)).
  have target := homeomorphism_inverse_continuous (inner_own_norm_homeomorphism (IP l)).
  have continuous_value : continuous (d b : X -> Y).
    move=> x.
    exact: (continuous_comp (continuous_comp (continuous_comp (source x)
      (on_field x (continuous_D _ bk) I)) (on_eval (D (degree b) x)))
      (target (d b x))).
  exact: (@continuous_map_measure_measurable R X Y L (d b) (euclidean_lebesgue_is_measure R m)
    (euclidean_lebesgue_borel_regular R m) continuous_value).
- move=> b x P bk [z [diff form]].
  have equal := @norm_higher_differential_unique R E F (N m) (N l) (hN m) (hN l)
    (fun i => Z i) (fun i => ev i) (fun i => ZN i) (fun i => hZ i) setT g (degree b) x
    (D (degree b) x) z (derivative _ bk x I) diff.
  have tuple_identity : [tuple u b j | j < degree b] = t b.
    by apply: eq_from_tnth=> j; rewrite tnth_mktuple /u ffunE.
  by rewrite /d equal form tuple_identity.
Qed.

End SmoothChartCoordinates.
