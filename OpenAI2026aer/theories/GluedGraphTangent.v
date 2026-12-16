(** OpenAI (2026), Proposition 7.3. The initial derivative of the glued graph *)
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

From Federer Require Import InnerConvex SubmanifoldCoordinateParametrisation
  SubmanifoldParametrisationStraightening NormCoordinateTangent.
From Allard Require Import AllardFiniteTangentProjector.
From Federer Require Import GrassmannSubspaces TangentConeUP.
From OpenAI2026aer Require Import GluedGraphCoordinates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedGraphTangent.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)) (a : X n).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).
Variables (f : E m -> E l) (A : set (X m)) (k : nat).
Local Notation H := (Hom (E m) (E l)).
Local Notation g := (@aer_glued_graph R m l p q a f).
Local Notation S := (g @` A : set (X n)).
Local Notation W := (horizontal @^-1` A : set (X n)).
Local Notation tau := (@allard_finite_tangent_projector R n m S).


(** Source for [aer_glued_graph_differential]: blueprint ce:center,
    eq:ce:geometry. The differential is the sum of the horizontal
    inclusion and the vertical lift of the given linear map. *)
Lemma aer_glued_graph_differential x (L : H) :
  has_norm_differential (N m) (N l) A f x L ->
  has_norm_differential (N m) (N n) A g x (j + hom_comp i L).
Proof.
move=> df.
have inside := norm_differential_interior df.
have bj := @norm_finite_linear_bounded R (E m) (E n) (N m) (N n) (GN m) (GN n)
  m _ (@coordinate_basisP R m) j.
have bi := @norm_finite_linear_bounded R (E l) (E n) (N l) (N n) (GN l) (GN n)
  l _ (@coordinate_basisP R l) i.
have di := norm_differential_postcompose (GN m) df bi.
have dg := norm_differential_add (GN n) (norm_differential_add (GN n)
  (norm_differential_linear (GN m) (GN n) inside bj) di)
  (norm_differential_constant (GN m) (GN n) a inside).
by rewrite addr0 in dg.
Qed.

Hypotheses (oa : open A) (convex : is_inner_convex A) (zero : A 0)
  (kp : (1 <= k)%N) (cf : norm_class (GN m) (GN l) A f k)
  (at0 : f 0 = 0) (df : has_norm_differential (N m) (N l) A f 0 0).

(** Source for [aer_glued_origin_tangent]: blueprint ce:center.
    Identify the tangent cone of the parametrised graph by
    Federer (1969), 3.1.22. The orthogonal projector onto this
    cone is the prescribed initial projector. *)
Theorem aer_glued_origin_tangent :
  [ /\ g 0 = a, has_norm_differential (N m) (N n) A g 0 j,
    forall v, N n (j v) = N m v & tau a = set_val T ].
Proof.
have chart := @aer_glued_graph_chart R m l T p q a frame f A k oa cf.
have high := @aer_glued_graph_manifold R m l T p q a frame f A k oa cf kp convex.
have base : g 0 = a.
  by rewrite /aer_glued_graph at0 !(lin0 (hom_linear _)) !add0r.
have dg := aer_glued_graph_differential df.
have nil : hom_comp i (0:H) = 0.
  by apply: hom_ext=> v; rewrite hom_compE !hom_zeroE (lin0 (hom_linear _)).
rewrite nil addr0 in dg.
have [iso [_ [orth [decomp [_ [_ [_ [_ plane]]]]]]]] :=
  mk2_9_2_comparison_frame frame.
split=> //; first by move=> v; exact (orthogonal_map_norm (IP m) (IP n) iso v).
have [sa wa] := norm_coordinate_backward_membership chart zero.
rewrite base in sa wa.
have [C dc] := (@norm_class_firstP R (E n) (E m) (N n) (N m) (GN n) (GN m)
  W horizontal).1 (norm_class_lower kp (norm_coordinate_class_forward chart)).
have d0 : has_norm_differential (N m) (N n) A g (horizontal a) j.
  by rewrite subrr (lin0 (hom_linear p)).
have [_ [_ tangent]] := norm_coordinate_tangent_inverse chart sa wa
  (norm_class_one_differential dc wa) d0.
have actual := @allard_finite_tangent_projector_specification R n m S k a kp high sa.
have [_ [Z [image _]]] := actual.
apply: (@allard_finite_tangent_projector_unique R n m S a _ _ actual).
split=> //; exists Z; split=> //.
rewrite plane; split.
- move=> v; rewrite -image tangent hom_compE; by exists (p v).
move=> v w; rewrite -image tangent=> [[u _ <-]].
have eqn : v-j (p v) = i (q v).
  by rewrite [Y0 in Y0 - _ = _](decomp v) [j _+i _]addrC addrK.
by rewrite hom_compE eqn (inner_symmetric (IP n)) orth.
Qed.
End GluedGraphTangent.
