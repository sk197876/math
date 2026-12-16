(** Kolasiński, Lemma 10.13(2). The chart covering consists of
    actual smooth embedded submanifolds. On a finite-measure
    portion of the source, the required transversality follows
    from the tangent comparison on the chart. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  HausdorffMeasure MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  EuclideanLebesgueDimensions LipschitzUP.
From Allard Require Import AllardGrassmann.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonChartTransverse
  ComparisonSmoothChart SupportRectifiability.
From MK2 Require Import ComparisonSmoothGraph.

Definition mk2_10_13_smooth_graph_is_submanifold :=
  @ComparisonSmoothGraph.mk2_10_13_smooth_graph_is_submanifold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonSmoothFiniteChart.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation H := (@hausdorff_measure R (X n) m).
Local Notation L := (@euclidean_lebesgue_measure R m).
Variables (S : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation chart g := (fun x : X m => (j x+i (g x):X n)).
Local Notation graph g := (chart g @` setT).

Theorem mk2_10_13_finite_smooth_chart_cover (A : set (X n)) (D : set (X m))
    (g : X m -> X l) (Lip : R) :
  (0 < m)%N -> (0 < l)%N -> mk2_8_2_projections S p q ->
  measure_measurable H A -> (H A < +oo)%E -> measure_measurable L D ->
  is_metric_lipschitz_bound setT g Lip -> chart g @` D `<=` A ->
  (forall k, (0 < k)%N -> measure_almost_everywhere_on H A
    [set z | @santilli_3_8_at_dimension R n m k (1/2) A z]) ->
  @mk2_has_countable_manifold_cover R n m (@is_euclidean_smooth_submanifold R n m) (chart g @` D).
Proof.
move=> m0 l0 frame measured_A finite_A measured_D lip_g included approx_A.
have measure_H := @hausdorff_measure_is_measure R (X n) m.
have transverse := @mk2_10_13_chart_tangent_transversality R m l S p q A D g Lip
  frame lip_g measured_D measured_A finite_A included.
have approx_C k (k0 : (0 < k)%N) : measure_almost_everywhere_on H (chart g @` D)
    [set z | @santilli_3_8_at_dimension R n m k (1/2) A z].
  apply: (@measure_null_subset R (X n) H measure_H _ _ _ (approx_A k k0)).
  by move=> z [Cz bad]; split=> //; exact: included z Cz.
have [u [smooth cover]] := @mk2_10_13_smooth_cover_in_chart R m l S p q A D g Lip m0 l0
  frame measured_A measured_D lip_g included transverse approx_C.
exists ((fun b => graph (u b)) @` [set: nat]); split.
- exact: sub_countable (card_image_le _ _) (countableP _).
split.
- by move=> B [b _ <-]; exact: mk2_10_13_smooth_graph_is_submanifold frame (smooth b).
apply: (measure_null_subset measure_H _ cover)=> z [Cz no_cover]; split; first exact Cz.
move=> [b _ Gz]; apply: no_cover; exists (graph (u b)); last exact Gz.
by exists b.
Qed.

End ComparisonSmoothFiniteChart.
