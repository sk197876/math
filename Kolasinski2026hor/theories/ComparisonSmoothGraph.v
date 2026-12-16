(** Kolasiński, Remark 9.11 and Lemma 10.13(2). A global smooth
    graph in adapted coordinates has one smooth straightening chart
    at each point, obtained by subtracting its vertical component. *)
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
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonSmoothGraph.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Variables (S : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation chart g := (fun x : X m => (j x+i (g x):X n)).
Local Notation graph g := (chart g @` setT).

Lemma mk2_10_13_smooth_graph_is_submanifold (g : E m -> E l) :
  mk2_8_2_projections S p q -> norm_class_all_orders (hN m) (hN l) setT g ->
  @is_euclidean_smooth_submanifold R n m (graph g).
Proof.
move=> frame smooth z Gz.
have [is_j [is_i [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have norm_j x : N n (j x) = N m x := orthogonal_map_norm (IP m) (IP n) is_j x.
have norm_i y : N n (i y) = N l y := orthogonal_map_norm (IP l) (IP n) is_i y.
have bounded_p := @norm_finite_linear_bounded R (E n) (E m) (N n) (N m) (hN n) (hN m)
  n _ (@coordinate_basisP R n) p.
have bounded_j := @norm_linear_isometry_bounded R (E m) (E n) (N m) (N n) j norm_j.
have bounded_i := @norm_linear_isometry_bounded R (E l) (E n) (N l) (N n) i norm_i.
have section_w x : p (chart g x) = x.
  by rewrite (linD (hom_linear p)) pj pi0 addr0.
have smooth_w k : norm_class (hN m) (hN n) setT (chart g) k.
  apply: (@norm_class_add R (E m) (E n) (N m) (N n) (hN m) (hN n) setT j (fun x => i (g x)) k).
  - exact: (@norm_class_linear R (E m) (E n) (N m) (N n) (hN m) (hN n) setT j k
      (fun x _ => norm_full_domain_interior (N m) x) bounded_j).
  exact: (@norm_class_postcompose_linear R (E m) (E l) (E n) (N m) (N l) (N n)
    (hN m) (hN l) (hN n) setT g i k bounded_i (smooth k)).
pose flatten := @norm_section_shear R (E n) (E m) p j (chart g).
pose lift := @norm_section_shear_inverse R (E n) (E m) p j (chart g).
have diffeo k := @norm_section_shear_diffeomorphism R (E n) (E m) (N n) (N m) (hN n) (hN m)
  p j bounded_p bounded_j pj setT (chart g) k (smooth_w k) (fun x _ => section_w x).
have flatten_w x : flatten (chart g x) = j x.
  by rewrite /flatten /norm_section_shear section_w addrAC subrr add0r.
have image_eq : flatten @` graph g = j @` setT.
  apply/seteqP; split=> y.
  - by move=> [a [x _ <-] <-]; exists x; last rewrite flatten_w.
  by move=> [x _ <-]; exists (chart g x); [exists x|rewrite flatten_w].
have rel_open : @relatively_open_set [the topologicalType of real_norm_metric_space (hN n)] (graph g) (graph g).
  exists setT; split; first exact openT.
  by rewrite setIT.
exact: (@smooth_diffeomorphism_plane_section R n m (graph g) (graph g) setT
  (hom_as_linear p) (hom_as_linear j) flatten lift z pj diffeo (fun _ _ => Logic.I) image_eq rel_open Gz).
Qed.

End ComparisonSmoothGraph.
