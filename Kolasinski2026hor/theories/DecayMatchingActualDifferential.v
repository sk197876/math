(** Kolasiński, Lemma 9.22, immediately before (ip:tilt).
    Choose a measurable representative of the ordinary differential
    of the scalar matching extension, using Federer 3.1.6. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology bigop.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate EuclideanOneNormDifferential
  EuclideanScalarCoordinateMaps EuclideanCoordinateTopology EuclideanHomInnerCharts EuclideanHomOperator EuclideanStiefelInnerSplitting
  FiniteCoordinates Hom HomInner HomInnerCoordinates HomSpaceTopology InnerMetric InnerNorm InnerNormInequalities InnerNormDifferential
  HilbertFormCompactness RealNormUP RealMetricBackground CoveringFamilyUP NormDifferentialUP NormDifferentialFiniteCalculus
  LipschitzUP LipschitzBasic NormMetricScaleContinuity
  MeasureUP MeasureAlmostUP MeasureAlmostBasic EuclideanLebesgueDimensions
  BorelFunctionBasic MeasurableFunctionUP MeasurablePostcomposition MeasurableTotalBasic PartialFunctionBasic.
From MK2 Require Import DecayActualLipschitzGradient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingActualDifferential.
Variables (R : realType) (m : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation HP := (@euclidean_hom_inner_productP R m 1).
Local Notation H := (inner_metric_space HP).
Local Notation NH := (inner_norm HP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation coord := (@euclidean_scalar_coordinate_map R 1 ord0).
Local Notation length D x := (N m ([ffun i : 'I_m => D x (@coordinate_basis R m i)] : X m)).
Variable u : X m -> R^o.

Theorem mk2_9_22_matching_actual_differential (B : R) :
  0 <= B -> (forall x y, `|u x-u y| <= B*N m (x-y)) ->
  exists D : X m -> Hom (E m) R^o,
    measure_almost_everywhere Leb [set x : X m | has_norm_differential (N m) abs setT u x (D x)] /\
    is_measure_measurable_function Leb (partial_function_total (fun x : X m => (length D x : real_line_metric R))) /\
    forall x, length D x <= B.
Proof.
move=> B0 lips.
pose f x := euclidean_one_embed (u x).
have lip_f : is_metric_lipschitz_bound setT f B.
  split=> // x y _ _.
  rewrite !inner_metric_distanceE /f euclidean_one_norm_coordinate /euclidean_one_embed !ffunE.
  exact: lips.
pose L := @mk2_9_19_total_lipschitz_gradient R m 1 f.
have [measured [_ [differential bound_L]]] := @mk2_9_19_lipschitz_gradient_data R m 1 f B lip_f.
pose D x := hom_comp coord (L x).
have evaluation_equality : (fun x : X m => coord (f x)) = u.
  by apply: funext=> x; exact: euclidean_one_embedK.
have actual : measure_almost_everywhere Leb [set x : X m | has_norm_differential (N m) abs setT u x (D x)].
  apply: (measure_almost_everywhere_mono LM _ differential)=> x diff.
  have ds := @norm_differential_postcompose R (E m) (E 1) R^o (N m) (N 1) abs (GN m) setT f x (L x) coord
    diff (euclidean_scalar_coordinate_bounded ord0).
  by change (has_norm_differential (N m) abs setT u x (D x)); rewrite -evaluation_equality.
have length_identity x : length D x=NH (L x).
  have square : (length D x)^+2 = (NH (L x))^+2.
    rewrite !inner_norm_sqr /euclidean_inner_product /euclidean_hom_inner_product.
    rewrite (hom_inner_orthonormal_sum _ _ (@coordinate_basisP R m) (@coordinate_basisP R m)
      (@euclidean_coordinate_orthonormal_family R m)).
    apply: eq_bigr=> i _.
    rewrite /D ffunE hom_compE -(inner_norm_sqr (IP 1)) euclidean_one_norm_coordinate.
    by rewrite -normrX (ger0_norm (sqr_ge0 _)) expr2.
  have same := congr1 Num.sqrt square.
  by rewrite !sqrtr_sqr !ger0_norm ?inner_norm_nonnegative in same.
have norm_continuous : continuous (fun F : H => (NH F : real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R H (real_line_metric R) _ 1 ler01)=> F G.
  by rewrite real_line_metric_distanceE inner_metric_distanceE mul1r; exact: inner_norm_reverse_triangle.
have length_measured := @measurable_total_borel_postcomposition R (X m) H (real_line_metric R) Leb LM
  (fun x => (L x : H)) (fun F => NH F) measured (continuous_borel_function norm_continuous).
exists D; split; first exact actual.
split.
- have same : (fun x : X m => (length D x : real_line_metric R)) = fun x => NH (L x).
    by apply: funext=> x; exact: length_identity.
  by rewrite same.
move=> x.
pose g := ([ffun i : 'I_m => D x (@coordinate_basis R m i)] : E m).
have square : D x g = (N m g)^+2.
  rewrite -{1}(euclidean_coordinate_expansion g) linear_sum inner_norm_sqr /euclidean_inner_product.
  by apply: eq_bigr=> i _; rewrite linearZ /= /g !ffunE.
have size := @hom_operator_norm_bound R (E m) (E 1) _ _ (IP m) (IP 1) m _ (@coordinate_basisP R m) (L x) g.
have cap := le_trans size (ler_wpM2r (inner_norm_nonnegative (IP m) g) (bound_L x)).
rewrite euclidean_one_norm_coordinate in cap.
change (is_true (`|D x g| <= B*N m g)) in cap.
rewrite square (ger0_norm (sqr_ge0 _)) in cap.
change (is_true (N m g <= B)).
case: (eqVneq (N m g) 0)=> [-> //|not_zero].
have positive : 0 < N m g by rewrite lt_def not_zero inner_norm_nonnegative.
by rewrite expr2 ler_pM2r in cap.
Qed.

End DecayMatchingActualDifferential.
