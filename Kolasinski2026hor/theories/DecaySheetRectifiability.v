(** Kolasiński, Lemma 9.15. A sheet and its part over a measurable
    restriction of the base are Hausdorff measurable and rectifiable.
    The sheets above a null part of the base have null union. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormInequalities EuclideanRectangularAdjoint OrthogonalMaps
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue HausdorffMeasure
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostBasic LipschitzUP LipschitzBasic LipschitzMeasurableImages
  CoveringFamilyUP MetricBoundedClosureLaws EuclideanLipschitzRectifiableImage
  RectifiableSetUP RectifiableFiniteHausdorffMass NullLipschitzArea.
From Allard Require Import AllardGrassmann AllardRectifiableVarifolds AllardRectifiabilityEquivalence.
From Menne2012 Require Import ProjectionPairGeometry Approximation315SheetChart.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetRectifiability.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation chart u := (fun x : X k => (j x+i (u x):X n)).
Local Notation base := (fun z : X n => (p z : X k)).

Lemma mk2_9_15_sheet_chart_bound (u : X k -> X l) (L : R) :
  mk2_8_2_projections T p q -> is_metric_lipschitz_bound setT u L ->
  is_metric_lipschitz_bound setT (chart u) (2+L).
Proof.
move=> frame lip_u.
have [is_j [is_i [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have norm_j x : N n (j x) = N k x := orthogonal_map_norm (IP k) (IP n) is_j x.
have norm_i y : N n (i y) = N l y := orthogonal_map_norm (IP l) (IP n) is_i y.
have lip_p : is_metric_lipschitz_bound setT base 1.
  split; first exact: ler01.
  move=> x y _ _; rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)).
  exact: (@menne_projection_contract R k l T p q (mk2_8_2_projections_menne frame) (x-y)).1.
exact: (@menne_3_15_sheet_chart_bilipschitz R k l p j i pj pi0 norm_j norm_i u L lip_u lip_p).1.
Qed.

Theorem mk2_9_15_sheet_rectifiable_over (u : X k -> X l) (D A : set (X k)) (L : R) :
  mk2_8_2_projections T p q -> is_metric_lipschitz_bound setT u L ->
  metric_set_bounded D -> measure_measurable Leb D -> measure_measurable Leb A ->
  @is_locally_rectifiable_set R n k ((chart u @` D) `&` base @^-1` A).
Proof.
move=> frame lip_u bounded_D measured_D measured_A.
have projection x : p (chart u x) = x.
  have [_ [_ [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
  by rewrite (linD (hom_linear p)) pj pi0 addr0.
have restricted : (chart u @` D) `&` base @^-1` A = chart u @` (D `&` A).
  apply/seteqP; split.
  - move=> z [[x Dx <-] Az].
    change (A (p (chart u x))) in Az.
    rewrite projection in Az.
    by exists x; first split.
  move=> z [x [Dx Ax] <-]; split; first by exists x.
  by change (A (p (chart u x))); rewrite projection.
rewrite restricted.
have lip := mk2_9_15_sheet_chart_bound frame lip_u.
have all_lip := metric_lipschitz_of_bound lip.
have measure_Leb := euclidean_lebesgue_is_measure R k.
have measurable := euclidean_lipschitz_measurable_image all_lip
  (measure_measurable_intersection measure_Leb measured_D measured_A).
have subset_D : D `&` A `<=` D by move=> x [Dx _].
have bounded := metric_bounded_subset subset_D bounded_D.
have subset_all : D `&` A `<=` setT by [].
have lip_sub := metric_lipschitz_of_bound (metric_lipschitz_bound_restrict subset_all lip).
have rect := euclidean_lipschitz_bounded_image_rectifiable bounded lip_sub.
exact: measure_rectifiable_locally_rectifiable measurable (rectifiable_hausdorff_measure_rectifiable rect).
Qed.

Theorem mk2_9_15_sheet_null_base (u : nat -> X k -> X l)
    (D : nat -> set (X k)) (L : nat -> R) :
  mk2_8_2_projections T p q -> (forall a, is_metric_lipschitz_bound setT (u a) (L a)) ->
  (forall a, Leb (D a) = 0%E) -> H (\bigcup_(a in setT) (chart (u a) @` D a)) = 0%E.
Proof.
move=> frame lips null.
apply: (measure_null_countable_union (@hausdorff_measure_is_measure R (X n) k)
  (countableP [set: nat]))=> a _.
apply: (null_hausdorff_lipschitz_image (mk2_9_15_sheet_chart_bound frame (lips a))).
by rewrite (euclidean_hausdorff_spherical_lebesgue (D a)).1 null.
Qed.

End DecaySheetRectifiability.
