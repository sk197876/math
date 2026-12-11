(** Federer (1969), 4.2.25, p. 421: oriented segments, the building
    blocks of the oriented simple curves of the second assertion of
    p. 421.  Supporting file.

    The oriented segment from a to b in R^d is the oriented 1-simplex
    [a, b] of 4.1.11, p. 365, which agrees with the oriented segment of
    4.1.8, p. 362 ([oriented_simplex_current_segment]).  The file
    records its boundary delta_b - delta_a (4.1.11, p. 365), its mass
    |b - a| (4.1.12, p. 368), its support in every convex set containing
    a and b, its integrality (4.1.22, p. 379, and 4.1.24, p. 381), the
    affine image f#[a, b] = [f(a), f(b)] for the flat Lipschitz image of
    4.1.14, p. 371 (4.1.11, p. 366, with 4.1.15, p. 373), and, in R^1,
    the subdivision [a, c] = [a, b] + [b, c] for all a, b, c: the
    oriented 2-simplex [a, b, c] is a 2 dimensional current in R^1,
    hence zero, and its boundary is [b, c] - [a, c] + [a, b]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom AffineMaps Biorthogonal RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormRegularity InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanAffineSmooth LipschitzUP LipschitzBasic CurrentSpaces
  CurrentBoundary CurrentDirac CurrentSupportGeometry CurrentMassSealed
  NormalCurrentsUP FlatCurrentsUP CurrentCompactMapProper
  CurrentCompactPushforwardAlgebra CurrentFlatLipschitzPushforwardSealed
  CurrentFlatSmoothPushforward CurrentPushforwardDataIndependence
  CurrentJoinAffineSourcePushforward ConvexHull OrientedSimplexCurrentUP
  OrientedSimplexCurrentSealed OrientedSimplexCurrentAffine
  OrientedSimplexCurrentLaws OrientedSimplexNormal
  OrientedSimplexCurrentBoundary OrientedSimplexCurrentLowDegrees
  OrientedSimplexHullSupport OrientedSimplexCurrentBoundaryRecursion
  CurrentSegmentMapUP OrientedSegmentCurrentSealed
  OrientedSegmentMass CurrentAboveDimension PolyhedralCurrentGenerators
  PolyhedralCurrentAlgebra PolyhedralCurrentUnion PolyhedralFullSimplex
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions InnerConvex
  BoundaryRectifiabilityLocalReplacement NormConvexHullDiameter.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [indecomposable_pair]: the vertex list (a, b) of the
    oriented 1-simplex [a, b], Federer 4.1.11, p. 365.  Definition. *)
Definition indecomposable_pair (X : Type) (a b : X) : 'I_2 -> X :=
  fun i => if val i == 0%N then a else b.

(** Source for [indecomposable_triple]: the vertex list (a, b, c) of
    the oriented 2-simplex [a, b, c], Federer 4.1.11, p. 365.
    Definition. *)
Definition indecomposable_triple (X : Type) (a b c : X) : 'I_3 -> X :=
  fun i => if val i == 0%N then a else if val i == 1%N then b else c.

Section IndecomposableCurveSegment.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation Fu d := (fun _ : E d => True).
Local Notation hFu d :=
  (fun (x : E d) (_ : True) => @norm_full_domain_interior R (E d) (N d) x).
Local Notation C d p := (@current_space R h2 d (Fu d) (hFu d) p).
Local Notation simplex d k v := (@OrientedSimplexCurrent.value R h2 d k v).
Local Notation bd d j T := (@current_boundary R h2 d j (Fu d) (hFu d) T).
Local Notation delta d x := (@dirac_current R h2 d (Fu d) (hFu d) x).
Local Notation M d p T := (@CurrentMass.value R h2 d p (Fu d) (hFu d) T).
Local Notation spt d p T := (@current_support R h2 d (Fu d) (hFu d) p T).
Local Notation MT d := (real_norm_metric_space (hN d)).
Local Notation Push d nu f hL T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 d nu 1%N (Fu d) (Fu nu)
    (hFu d) (hFu nu) f (fun _ _ => Logic.I) hL T hT).

(** Source for [indecomposable_segment]: the oriented segment [a, b]
    in R^d, the oriented 1-simplex of Federer 4.1.11, p. 365 (equal to
    the oriented segment of 4.1.8, p. 362).  Definition. *)
Definition indecomposable_segment d (a b : E d) : C d 1 :=
  simplex d 1%N (indecomposable_pair a b).

Local Notation seg d a b := (@indecomposable_segment d a b).

(** Source for [indecomposable_segment_flat]: [a, b] is a flat chain,
    Federer 4.1.12, p. 368, and 4.1.11, p. 365. *)
Lemma indecomposable_segment_flat d (a b : E d) :
  @is_flat_current R h2 d 1%N (Fu d) (hFu d) (seg d a b).
Proof. exact: oriented_simplex_current_flat. Qed.

(** Source for [indecomposable_segment_normal]: [a, b] is a normal
    current, Federer 4.1.12, p. 368. *)
Lemma indecomposable_segment_normal d (a b : E d) :
  @is_normal_current R h2 d (Fu d) (hFu d) 1%N (seg d a b).
Proof. exact: oriented_simplex_current_normal. Qed.

(** Source for [indecomposable_segment_boundary]: d[a, b] = delta_b -
    delta_a, Federer 4.1.11, p. 365 (4.1.8, p. 362). *)
Lemma indecomposable_segment_boundary d (a b : E d) :
  bd d 0%N (seg d a b) = delta d b - delta d a.
Proof.
rewrite /indecomposable_segment oriented_simplex_current_boundary_segment.
rewrite oriented_simplex_current_point.
by rewrite /current_simplex_tail /current_simplex_face /indecomposable_pair.
Qed.

(** Source for [indecomposable_segment_mass]: M[a, b] = |b - a|,
    Federer 4.1.12, p. 368. *)
Lemma indecomposable_segment_mass d (a b : E d) :
  M d 1%N (seg d a b) = (N d (b - a))%:E.
Proof.
have hS : @is_current_segment_domain R d (Fu d) a b by move=> t _.
have e := @oriented_simplex_current_segment R h2 d
  (indecomposable_pair a b) hS.
rewrite /indecomposable_segment e.
exact: (@oriented_segment_current_mass R h2 d (Fu d) (hFu d) a b hS).
Qed.

(** Source for [indecomposable_segment_convex_support]: spt[a, b] is
    contained in every convex set containing a and b, Federer 4.1.11,
    p. 365. *)
Lemma indecomposable_segment_convex_support d (a b : E d) (H : set (E d)) :
  is_inner_convex H -> H a -> H b -> spt d 1%N (seg d a b) `<=` H.
Proof.
move=> hH ha hb.
apply: (@oriented_simplex_current_convex_support R h2 d 1%N
  (indecomposable_pair a b) H hH)=> i.
by rewrite /indecomposable_pair; case: (val i == 0%N).
Qed.

(** Source for [indecomposable_segment_integral]: [a, b] belongs to
    P_1(R^d) c I_1(R^d), Federer 4.1.22, p. 379, and 4.1.24, p. 381. *)
Lemma indecomposable_segment_integral d (a b : E d) :
  @is_integral_current R h2 d (Fu d) (hFu d) 1%N (seg d a b).
Proof.
apply: integral_polyhedral_current_is_integral.
pose K := @closed_ball_index R d a (N d (b - a)).
exists K.
rewrite /indecomposable_segment -polyhedral_full_simplex.
apply: integral_polyhedral_current_generator.
apply: convex_hull_least.
- move=> x [i <-]; rewrite /K /closed_ball_index /= /indecomposable_pair.
  case: (val i == 0%N); last exact: lexx.
  rewrite subrr (real_seminorm_zero (hN d).1).
  exact: (real_seminorm_nonnegative (hN d).1).
- exact: (@norm_ball_inner_convex R (E d) (N d) (hN d) a (N d (b - a))).
Qed.

(** Source for [indecomposable_segment_affine]: f#[a, b] = [f(a), f(b)]
    for an affine map f, Federer 4.1.11, p. 366, with the flat image of
    4.1.14, p. 371, equal to the smooth image by 4.1.15, p. 373. *)
Lemma indecomposable_segment_affine d nu (f : E d -> E nu)
    (hf : is_affine_map f) (a b : E d) hL hT :
  Push d nu f hL (seg d a b) hT = seg nu (f a) (f b).
Proof.
pose v := indecomposable_pair a b.
pose hSmooth := @euclidean_affine_map_smooth R d nu (Fu d) (hFu d) f hf.
have hCompact := (@oriented_simplex_current_normal R h2 d 1%N v).2.
pose hProper := @current_compact_map_proper R h2 d nu 1%N (Fu d) (Fu nu)
  (hFu d) (simplex d 1%N v) f (fun _ _ => Logic.I)
  (norm_class_continuous (hSmooth 0%N)) hCompact.
rewrite /indecomposable_segment -/v.
rewrite (@current_flat_lipschitz_pushforward_smooth R h2 d nu 1%N (Fu d)
  (Fu nu) (hFu d) (hFu nu) f (fun _ _ => Logic.I) hL (simplex d 1%N v) hT
  hSmooth hProper).
have hAff := @oriented_simplex_current_affine R h2 d nu f hf 1%N v hCompact.
have -> : indecomposable_pair (f a) (f b) = (fun k => f (v k)).
  by apply: funext=> k; rewrite /v /indecomposable_pair; case: (val k == 0%N).
apply: eq_trans _ hAff.
exact: current_pushforward_data_independent.
Qed.

(** Source for [indecomposable_line_segment_add]: in R^1,
    [a, c] = [a, b] + [b, c] for all a, b, c: the 2 dimensional current
    [a, b, c] in R^1 is zero and d[a, b, c] = [b, c] - [a, c] + [a, b],
    Federer 4.1.11, p. 365. *)
Lemma indecomposable_line_segment_add (a b c : E 1) :
  seg 1%N a c = seg 1%N a b + seg 1%N b c.
Proof.
have hZero : simplex 1%N 2%N (indecomposable_triple a b c) = 0.
  exact: (@current_above_dimension R h2 1%N 2%N (ltnSn 1%N) (Fu 1%N)
    (hFu 1%N)).
have hB := @oriented_simplex_current_boundary R h2 1%N 1%N
  (indecomposable_triple a b c).
rewrite hZero linear0 in hB.
rewrite !big_ord_recl big_ord0 addr0 /= in hB.
have e0 : current_simplex_face (indecomposable_triple a b c) ord0 =
    indecomposable_pair b c.
  by apply: funext=> i; rewrite /current_simplex_face /indecomposable_pair
    /indecomposable_triple; case: i=> [[|[|i]] hi].
have e1 : current_simplex_face (indecomposable_triple a b c)
    (lift ord0 ord0) = indecomposable_pair a c.
  by apply: funext=> i; rewrite /current_simplex_face /indecomposable_pair
    /indecomposable_triple; case: i=> [[|[|i]] hi].
have e2 : current_simplex_face (indecomposable_triple a b c)
    (lift ord0 (lift ord0 ord0)) = indecomposable_pair a b.
  by apply: funext=> i; rewrite /current_simplex_face /indecomposable_pair
    /indecomposable_triple; case: i=> [[|[|i]] hi].
rewrite e0 e1 e2 /= expr0 expr1 scale1r scaleN1r in hB.
have e3 : (-1 : R) ^+ bump 0 (bump 0 0) = 1.
  by rewrite /bump /= expr2 mulN1r opprK.
rewrite e3 scale1r in hB.
rewrite /indecomposable_segment -[LHS]addr0 hB addrCA addNKr.
by rewrite addrC.
Qed.
End IndecomposableCurveSegment.
