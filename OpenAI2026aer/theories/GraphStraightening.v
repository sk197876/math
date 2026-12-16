(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    Smoothness of the surface from the area equation in one chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  NormCoordinateSystemUP NormDifferentialUP NormClassOneUP SubmanifoldChartsUP SubmanifoldEquivalences
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  InnerNormTopologyAdapters NormOpenPreimage NormClassZeroTopology NormDifferentialArithmetic
  CurrentMapDifferential EuclideanHomInnerCharts.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import AdjointLaws AdjointUP InnerProductUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormDifferentialLinear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GraphStraightening.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation RN d := (real_norm_metric_space (GN d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation hH := (@euclidean_hom_inner_productP R m l).
Local Notation NH := (inner_norm hH).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m l).
Local Notation GA := (projection_grassmann R n m).
Local Notation adj := euclidean_rectangular_adjoint.
Variables (S W : set (X n)) (A : set (X m)) (T : GA)
  (p : Hom (E n) (E m)) (q : Hom (E n) (E l)) (psi : E m -> E n).
Hypotheses (frame : mk2_8_2_projections T p q)
  (chart : is_norm_coordinate_system (GN n) (GN m) S W A p psi 2%N).
Local Notation j := (adj p).
Local Notation i := (adj q).
Local Notation f := (fun x : X m => q (psi x)).

(** Source for [aer_chart_shrink]: blueprint ce:constancy,
    restriction to an open subset of the parameter domain. *)
Lemma aer_chart_shrink (B : set (X m)) :
  open B -> B `<=` A ->
  @open [the topologicalType of X n] (W `&` (p @^-1` B)) /\
  is_norm_coordinate_system (GN n) (GN m) S (W `&` (p @^-1` B)) B p psi 2%N.
Proof.
move=> ob ba.
have ob' := (inner_norm_openP (IP m) B).1 ob.
have cf := norm_coordinate_class_forward chart.
have ow := @norm_class_zero_open_preimage R (E n) (E m) (N n) (N m) (GN n) (GN m)
  W B p (norm_class_continuous cf) ob'.
split; first exact: (inner_norm_openP (IP n) _).2 ow.
constructor.
- apply: (norm_class_open_restriction (@subIsetl _ _ _) _ cf).
  move=> y wy; exact: (norm_domain_interior_neighbourhood (GN n) _ y).2 (ow y wy).
- apply: (norm_class_open_restriction ba _ (norm_coordinate_class_backward chart)).
  move=> x bx; exact: (norm_domain_interior_neighbourhood (GN m) _ x).2 (ob' x bx).
- by move=> y [_ by'].
- apply/seteqP; split.
  + move=> _ [x bx <-]; have ax := ba x bx.
    have [sy wy] := norm_coordinate_backward_membership chart ax.
    by split=> //; split=> //; rewrite /preimage /= (norm_coordinate_cancel chart ax).
  move=> y [sy [wy by']]; exists (p y)=> //; exact: (norm_coordinate_base_inverse chart sy wy).
move=> x bx; exact: (norm_coordinate_cancel chart (ba _ bx)).
Qed.

(** Source for [aer_smooth_graph]: blueprint ce:constancy,
    last sentence. The same straightening and inverse work in all
    orders, as in Kolasiński, Lemma 10.13(2). *)
Theorem aer_smooth_graph :
  norm_class_all_orders (GN m) (GN l) A f ->
  @is_euclidean_smooth_submanifold R n m (S `&` W).
Proof.
move=> smooth.
rewrite -(norm_coordinate_image chart).
have [_ [_ [_ [decomp [pj _]]]]] := mk2_9_2_comparison_frame frame.
have bp := @norm_finite_linear_bounded R (E n) (E m) (N n) (N m) (GN n) (GN m)
  n _ (@coordinate_basisP R n) p.
have bj := @norm_finite_linear_bounded R (E m) (E n) (N m) (N n) (GN m) (GN n)
  m _ (@coordinate_basisP R m) j.
have bi := @norm_finite_linear_bounded R (E l) (E n) (N l) (N n) (GN l) (GN n)
  l _ (@coordinate_basisP R l) i.
have sa k : norm_class (GN m) (GN n) A psi k.
  have cj := @norm_class_linear R (E m) (E n) (N m) (N n) (GN m) (GN n) A j k
    (fun x ax => (norm_class_continuous (smooth k) ax).1) bj.
  have ci := @norm_class_postcompose_linear R (E m) (E l) (E n) (N m) (N l) (N n)
    (GN m) (GN l) (GN n) A f i k bi (smooth k).
  apply: (norm_class_domain_agreement _ (norm_class_add cj ci))=> x ax.
  by move: (decomp (psi x)); rewrite (norm_coordinate_cancel chart ax)=> eqn; exact: esym eqn.
pose flatten := @norm_section_shear R (E n) (E m) p j psi.
pose lift := @norm_section_shear_inverse R (E n) (E m) p j psi.
have diffeo k := @norm_section_shear_diffeomorphism R (E n) (E m) (N n) (N m)
  (GN n) (GN m) p j bp bj pj A psi k (sa k) (fun x ax => norm_coordinate_cancel chart ax).
have flat x (ax : A x) : flatten (psi x) = j x.
  by rewrite /flatten /norm_section_shear (norm_coordinate_cancel chart ax) addrAC subrr add0r.
have image : flatten @` (psi @` A) = j @` A.
  apply/seteqP; split.
  - by move=> _ [y [x ax <-] <-]; exists x=> //; rewrite flat.
  by move=> _ [x ax <-]; exists (psi x); [exists x|exact: flat].
have rel : @relatively_open_set [the topologicalType of RN n] (psi @` A) (psi @` A).
  by exists setT; split; [exact: openT|rewrite setIT].
have inside : psi @` A `<=` p @^-1` A.
  by move=> _ [x ax <-]; rewrite /preimage /= (norm_coordinate_cancel chart ax).
move=> z gz.
exact: (@smooth_diffeomorphism_plane_section R n m (psi @` A) (psi @` A) A
  (hom_as_linear p) (hom_as_linear j) flatten lift z pj diffeo inside image rel gz).
Qed.
End GraphStraightening.
