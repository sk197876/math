(** OpenAI (2026), Proposition 7.3. Coordinates on a graph over the original plane *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedGraphCoordinates.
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
Variable f : E m -> E l.

(** Source for [aer_glued_graph]: blueprint ce:center,
    eq:ce:geometry. Translate the graph back to the original
    point of the varifold. *)
Definition aer_glued_graph (x : E m) := j x + i (f x) + a.

Local Notation g := aer_glued_graph.

(** Source for [aer_glued_graph_cancel]: blueprint ce:center,
    the graph coordinates in the initial cylinder. *)
Lemma aer_glued_graph_cancel : cancel g horizontal /\ forall x, vertical (g x) = f x.
Proof.
have [_ [_ [_ [_ [pj [qi [pi [qj _]]]]]]]] := mk2_9_2_comparison_frame frame.
split=> x; rewrite /aer_glued_graph addrK.
- by rewrite (linD (hom_linear p)) pj pi addr0.
by rewrite (linD (hom_linear q)) qi qj add0r.
Qed.

(** Source for [aer_glued_graph_vertical]: blueprint ce:center,
    eq:ce:geometry. The height over the horizontal coordinate
    is precisely the vertical discrepancy. *)
Lemma aer_glued_graph_vertical z :
  N n (z-g (horizontal z)) = N l (vertical z-f (horizontal z)).
Proof.
have [_ [orth [_ [decomp _]]]] := mk2_9_2_comparison_frame frame.
have iso := orthogonal_map_norm (IP l) (IP n) orth.
have eqn : z-g (horizontal z) = i (vertical z-f (horizontal z)).
  have calc (u v w : E n) : u+v-(u+w)=v-w by rewrite [u+v]addrC opprD addrA addrK.
  rewrite /aer_glued_graph opprD addrA addrAC (linB (hom_linear i)).
  by rewrite [Y0 in Y0 - _ = _](decomp (z-a)) calc.
by rewrite eqn; exact (iso _).
Qed.

Variables (A : set (X m)) (k : nat).
Hypotheses (oa : open A) (cf : norm_class (GN m) (GN l) A f k).
Local Notation S := (g @` A : set (X n)).
Local Notation W := (horizontal @^-1` A : set (X n)).
Local Notation sys := (is_norm_coordinate_system (GN n) (GN m) S W A horizontal g k).

(** Source for [aer_glued_graph_forward]: blueprint ce:center,
    eq:ce:geometry. Restrict the affine projection to the cylinder
    over the whole parameter domain. *)
Lemma aer_glued_graph_forward : norm_class (GN n) (GN m) W horizontal k.
Proof.
have bp := @norm_finite_linear_bounded R (E n) (E m) (N n) (N m) (GN n) (GN m)
  n _ (@coordinate_basisP R n) p.
have full x (_ : @setT (E n) x) := norm_full_domain_interior (N n) x.
have all : norm_class (GN n) (GN m) setT horizontal k.
  apply: (norm_class_domain_agreement _
    (norm_class_subtract (norm_class_linear (GN n) (GN m) k full bp)
      (norm_class_constant (GN n) (GN m) (p a) k full)))=> z _.
  by rewrite (linB (hom_linear p)).
have pre := @norm_class_zero_open_preimage R (E n) (E m) (N n) (N m) (GN n) (GN m)
  setT A horizontal (norm_class_continuous all) ((inner_norm_openP (IP m) A).1 oa).
apply: (norm_class_open_restriction (fun _ _ => I) _ all)=> x wx.
have [r [rp near]] := (norm_domain_interior_neighbourhood (GN n) _ x).2
  (pre x (conj I wx)).
by exists r; split=> // y small; exact (near y small).2.
Qed.

(** Source for [aer_glued_graph_chart]: blueprint ce:center,
    eq:ce:geometry. The parametrisation and the affine projection
    have the class of the vertical function. *)
Lemma aer_glued_graph_chart : sys.
Proof.
have cancel0 := aer_glued_graph_cancel.1.
constructor.
- exact aer_glued_graph_forward.
- have inside x (ax : A x) := (norm_class_continuous cf ax).1.
  have bj := @norm_finite_linear_bounded R (E m) (E n) (N m) (N n) (GN m) (GN n)
    m _ (@coordinate_basisP R m) j.
  have bi := @norm_finite_linear_bounded R (E l) (E n) (N l) (N n) (GN l) (GN n)
    l _ (@coordinate_basisP R l) i.
  have ci := @norm_class_postcompose_linear R (E m) (E l) (E n) (N m) (N l) (N n)
    (GN m) (GN l) (GN n) A f i k bi cf.
  exact (norm_class_add (norm_class_add (norm_class_linear (GN m) (GN n) k inside bj) ci)
    (norm_class_constant (GN m) (GN n) a k inside)).
- by move=> x.
- apply/seteqP; split; last by move=> x [sx _].
  move=> x sx; split=> //; move: sx=> [u au <-].
  by rewrite /preimage /= cancel0.
by move=> x _; apply: cancel0.
Qed.

(** Source for [aer_glued_graph_manifold]: blueprint ce:center.
    Use the coordinate criterion of Federer (1969), 3.1.19
    on a convex domain of the vertical function. *)
Theorem aer_glued_graph_manifold :
  (1 <= k)%N -> is_inner_convex A -> @is_euclidean_submanifold R n m k S.
Proof.
move=> kp convex.
have chart := aer_glued_graph_chart.
apply: (open_parametrisations_submanifold kp).
apply: (convex_coordinates_open_parametrisations kp).
move=> _ [x ax <-].
exists W, A, horizontal, g.
have inside := (norm_coordinate_backward_membership chart ax).2.
split; first exact (norm_class_continuous (norm_coordinate_class_forward chart) inside).1.
split=> //; split; first exact (norm_coordinate_class_forward chart).
split; first exact (norm_coordinate_class_backward chart).
split; first by move=> y.
split; first by move=> y ay; exact (norm_coordinate_backward_membership chart ay).2.
split; first exact (norm_coordinate_image chart).
exact (norm_coordinate_cancel chart).
Qed.
End GluedGraphCoordinates.
