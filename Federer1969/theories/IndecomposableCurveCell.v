(** Federer (1969), 4.2.25, p. 421: the members of P_1(R^n) as sums
    of segments.  Supporting file.

    The assertion (d) of p. 421 is first verified "in the special case
    when T in P_1(R^n) by a simple combinatorial argument".  By
    4.1.32, p. 393, every T in P_1(R^n) equals sum_i r_i S_i with
    positive integers r_i, oriented convex 1-cells S_i and
    M(T) = sum_i r_i M(S_i).  An oriented convex 1-cell is
    f#(E^1 restricted to W) for a compact W in R^1 described by finitely
    many linear inequalities and an affine map f : R^1 -> R^n.  Such a
    W is empty, a point, or an interval [a, b] with a < b; in the
    first two cases the cell is zero (4.1.15, p. 373), and in the last
    one E^1 restricted to W is +-[a, b] (4.1.32, p. 393, and 4.1.11,
    p. 366), so that the cell is a segment [f(u), f(v)].  The file
    proves that every oriented convex 1-cell is a segment and that
    every T in P_1(R^n) equals sum_i r_i [p_i, q_i] with
    M(T) = sum_i r_i |q_i - p_i|. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom AffineMaps RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  EuclideanOneNormDifferential LipschitzUP LipschitzBasic
  MetricLocalLipschitzContinuity RealMetricBackground CenteredSectionBounds
  ConvexHull
  InnerConvex FiniteIndependence SmoothCompactSet CurrentSpaces
  CurrentMassSealed IntegralCurrentClassesUP
  OrientedSimplexCurrentSealed OrientedSimplexCurrentLaws
  OrientedSimplexCurrentAffine CurrentCompactPushforwardAlgebra
  CurrentJoinAffineSourcePushforward EuclideanCharacteristicRestriction
  EuclideanRestrictedCompactSupport EuclideanRestrictionLaws
  PolyhedralConvexCellDefinitions OrientedConvexCellGeometry
  EuclideanPolyhedralRegionLaws NonzeroCovectorAffinePlane
  EuclideanScalarCoordinateMaps CurrentSimplexFrame
  PolyhedralCurrentGenerators FullSimplexEuclideanOrientation
  PolyhedralCurrentUnion PolyhedralCellDecompositionUP
  PolyhedralConvexCellDecomposition
  IndecomposableCurveSegment IndecomposableCurvePath.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurveCell.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation Fu d := (fun _ : E d => True).
Local Notation hFu d :=
  (fun (x : E d) (_ : True) => @norm_full_domain_interior R (E d) (N d) x).
Local Notation C d p := (@current_space R h2 d (Fu d) (hFu d) p).
Local Notation M d p T := (@CurrentMass.value R h2 d p (Fu d) (hFu d) T).
Local Notation MT d := (real_norm_metric_space (hN d)).
Local Notation seg d a b := (@indecomposable_segment R h2 d a b).
Local Notation emb := (@euclidean_one_embed R).
Local Notation prj := (@euclidean_one_project R).
Local Notation path := (@indecomposable_path R h2 n).

(** Source for [indecomposable_line_segment_point]: [a, a] = 0 in
    R^1, from [a, a] = [a, a] + [a, a], Federer 4.1.11, p. 365. *)
Lemma indecomposable_line_segment_point (a : E 1%N) : seg 1%N a a = 0.
Proof.
have e := @indecomposable_line_segment_add R h2 a a a.
by apply/eqP; move/eqP: e; rewrite eq_sym -subr_eq0 addrK.
Qed.

(** Source for [indecomposable_line_segment_reverse]: [b, a] =
    -[a, b] in R^1, from [a, b] + [b, a] = [a, a] = 0, Federer
    4.1.11, p. 365. *)
Lemma indecomposable_line_segment_reverse (a b : E 1%N) :
  seg 1%N b a = - seg 1%N a b.
Proof.
have e := @indecomposable_line_segment_add R h2 a b a.
rewrite indecomposable_line_segment_point in e.
by apply/eqP; rewrite -addr_eq0 addrC -e.
Qed.

(** Source for [indecomposable_segment_point]: [p, p] = 0 in R^n,
    Federer 4.1.11, p. 365. *)
Lemma indecomposable_segment_point (p : E n) : seg n p p = 0.
Proof.
have e := @indecomposable_path_affine R h2 n p 0 0 0.
rewrite indecomposable_path_point !scaler0 !addr0 in e.
by rewrite -e.
Qed.

(** Source for [indecomposable_coordinate_nonzero]: the coordinate
    covector of R^1 is not zero, Federer 2.6.5, p. 119. *)
Lemma indecomposable_coordinate_nonzero :
  (@euclidean_scalar_coordinate_map R 1%N ord0) != 0.
Proof.
apply/eqP=> h.
have := congr1 (fun g : Hom (E 1%N) R^o => g (emb 1)) h.
rewrite hom_zeroE /= /euclidean_one_embed ffunE.
by move/eqP; rewrite oner_eq0.
Qed.

(** Source for [indecomposable_project_continuous]: the coordinate
    p : R^1 -> R is continuous, being an isometry, Federer 2.6.5,
    p. 119. *)
Lemma indecomposable_project_continuous :
  continuous (fun x : MT 1%N => (prj x : real_line_metric R)).
Proof.
apply: metric_local_lipschitz_continuous_whole.
apply: metric_lipschitz_is_local; exists 1; split; first exact: ltr01.
split; first exact: ler01.
move=> x y _ _.
rewrite real_line_metric_distanceE real_norm_metric_distanceE.
by rewrite indecomposable_project_norm mul1r.
Qed.

(** Source for [indecomposable_region_segment]: E^1 restricted to a
    compact region W in R^1 described by finitely many linear
    inequalities is a segment [u, v] of R^1: zero if W is contained in
    a point (4.1.15, p. 373), and +-[a, b] if W = [a, b] with a < b
    (4.1.32, p. 393). *)
Lemma indecomposable_region_segment (W : set (E 1%N))
    (hRegion : @is_compact_polyhedral_region R 1%N W) :
  exists u v : E 1%N,
    @euclidean_fundamental_restricted_current R h2 1%N W
      (@compact_euclidean_region_measurable R 1%N W hRegion.1) =
    seg 1%N u v.
Proof.
set hWm := @compact_euclidean_region_measurable R 1%N W hRegion.1.
have hconv := @compact_polyhedral_region_convex R 1%N W hRegion.
have hzero c : W `<=` [set x | prj x = c] ->
    @euclidean_fundamental_restricted_current R h2 1%N W hWm = 0.
  move=> hc.
  apply: (@euclidean_polyhedral_region_lower_plane_zero R h2 1%N 0%N
    (ltn0Sn 0) W [set x : E 1%N | euclidean_scalar_coordinate_map ord0 x = c]
    hRegion hWm (@nonzero_covector_successor_affine_plane R 0%N
      (euclidean_scalar_coordinate_map ord0) c
      indecomposable_coordinate_nonzero)).
  by move=> x hx; exact: hc x hx.
have [hne|hempty] := pselect (W !=set0); last first.
  exists (emb 0), (emb 0); rewrite indecomposable_line_segment_point.
  apply: (hzero 0)=> x hx; exfalso; apply: hempty; by exists x.
pose A : set (real_line_metric R) :=
  [set (prj x : real_line_metric R) | x in W].
have hneA : A !=set0 by have [x hx] := hne; exists (prj x), x.
have hcA : compact A.
  apply: (@continuous_compact (MT 1%N) (real_line_metric R)
    (fun x : MT 1%N => (prj x : real_line_metric R)) W); last first.
    exact: hRegion.1.
  exact: continuous_subspaceT indecomposable_project_continuous.
have [a [b [[xa hxa ea] [[xb hxb eb] [hab hsub]]]]] :=
  @compact_scalar_interval_hull R A hneA hcA.
have hin x : W x -> a <= prj x <= b.
  by move=> hx; have := hsub (prj x) (ex_intro2 _ _ x hx erefl);
    rewrite /= in_itv.
case: (eqVneq a b)=> [eab|nab].
  exists (emb 0), (emb 0); rewrite indecomposable_line_segment_point.
  apply: (hzero a)=> x /hin; rewrite -eab=> h.
  by apply/eqP; rewrite eq_le andbC.
have hlt : a < b by rewrite lt_neqAle nab hab.
have exa : xa = emb a by rewrite -ea euclidean_one_projectK.
have exb : xb = emb b by rewrite -eb euclidean_one_projectK.
subst xa xb.
pose v := indecomposable_pair (emb a) (emb b).
have hv0 : v ord0 = emb a by [].
have hv1 : v ord_max = emb b by [].
have hWhull : W = @polyhedral_simplex_vertex_hull R 1%N 1%N v.
  apply/seteqP; split=> x hx.
    have /andP [hx0 hx1] := hin x hx.
    pose t := (prj x - a) / (b - a).
    have hba : b - a != 0 by rewrite subr_eq0 eq_sym.
    have ht0 : 0 <= t by apply: divr_ge0; lra.
    have ht1 : t <= 1 by rewrite ler_pdivrMr ?subr_gt0 // mul1r; lra.
    have ex : x = (1 - t) *: emb a + t *: emb b.
      apply/ffunP=> i; rewrite (ord1 i) !ffunE.
      have e (c u : R) : c *: (u : R^o) = c * u by [].
      rewrite !e; rewrite /t /euclidean_one_project in hx0 hx1 *.
      by field.
    rewrite ex; apply: (@convex_hull_convex R (E 1%N) _ (emb a) (emb b) _ _ t
      ht0 ht1).
      by apply: convex_hull_includes; exists ord0.
    by apply: convex_hull_includes; exists ord_max.
  apply: (convex_hull_least _ hconv) hx=> y [i <-].
  rewrite /v /indecomposable_pair; case: (val i == 0%N); first exact: hxa.
  exact: hxb.
have hnd : is_nondegenerate_current_simplex v.
  move=> c; rewrite big_ord1=> /eqP; rewrite scaler_eq0=> /orP [/eqP h0|he] i.
    by rewrite (ord1 i).
  exfalso; move: he.
  rewrite /current_simplex_edge_family /v /indecomposable_pair /= subr_eq0.
  move=> /eqP /(congr1 (fun x : E 1%N => prj x)).
  rewrite !euclidean_one_embedK=> eba.
  by move: hlt; rewrite eba ltxx.
have [hR [c [hc hsimp]]] :=
  @full_simplex_euclidean_orientation R h2 1%N v hnd.
have eW : @euclidean_fundamental_restricted_current R h2 1%N W hWm =
    @euclidean_fundamental_restricted_current R h2 1%N
      (@polyhedral_simplex_vertex_hull R 1%N 1%N v)
      (@compact_euclidean_region_measurable R 1%N
        (@polyhedral_simplex_vertex_hull R 1%N 1%N v) hR.1).
  exact: euclidean_restricted_current_set_congruence.
rewrite eW; case: hc=> ec; rewrite ec in hsimp.
  exists (emb a), (emb b).
  by rewrite /indecomposable_segment hsimp scale1r.
exists (emb b), (emb a).
rewrite indecomposable_line_segment_reverse /indecomposable_segment hsimp.
by rewrite scaleN1r opprK.
Qed.

(** Source for [indecomposable_cell_segment]: every oriented convex
    1-cell in R^n is a segment [p, q], Federer 4.1.32, p. 393, with
    4.1.11, p. 366. *)
Lemma indecomposable_cell_segment (S : C n 1%N) :
  @is_oriented_convex_cell R h2 n 1%N S -> exists p q : E n, S = seg n p q.
Proof.
move=> [W [hRegion [f [hf ->]]]].
have [u [v huv]] := indecomposable_region_segment hRegion.
exists (f u), (f v).
have hc := @oriented_simplex_current_compact R h2 1%N 1%N
  (indecomposable_pair u v).
have e1 : @polyhedral_oriented_cell_image R h2 n 1%N W hRegion.1 f hf =
    @current_join_affine_current R h2 1%N n f hf 1%N (seg 1%N u v) hc.
  rewrite /polyhedral_oriented_cell_image /current_join_affine_current.
  by apply: current_compact_map_pushforward_congruence.
rewrite e1 (@oriented_simplex_current_affine R h2 1%N n f hf 1%N).
rewrite /indecomposable_segment; congr OrientedSimplexCurrent.value.
by apply: funext=> k; rewrite /indecomposable_pair; case: (val k == 0%N).
Qed.

(** Source for [indecomposable_polyhedral_segments]: every T in
    P_1(R^n) equals sum_i r_i [p_i, q_i] with positive integers r_i
    and M(T) = sum_i r_i |q_i - p_i|, Federer 4.1.32, p. 393. *)
Lemma indecomposable_polyhedral_segments (T : C n 1%N) :
  @is_integral_polyhedral_current R h2 n 1%N (Fu n) (hFu n) T ->
  exists q (r : 'I_q -> nat) (p0 p1 : 'I_q -> E n),
    T = \sum_i (r i)%:R *: seg n (p0 i) (p1 i) /\
    M n 1%N T = (\sum_i (r i)%:R * N n (p1 i - p0 i))%:E.
Proof.
move=> hT.
have [q [r [S hD]]] := @integral_polyhedral_union_convex_cell_decomposition
  R h2 n 0%N T hT.
have hS i : exists pq : E n * E n, S i = seg n pq.1 pq.2.
  have [p [p' e]] := indecomposable_cell_segment (integral_cell_member hD i).
  by exists (p, p').
have [g hg] := choice hS.
exists q, r, (fun i => (g i).1), (fun i => (g i).2); split.
  rewrite (integral_cell_current_sum hD).
  by apply: eq_bigr=> i _; rewrite hg.
rewrite (integral_cell_mass_sum hD) -sumEFin.
apply: eq_bigr=> i _.
by rewrite hg indecomposable_segment_mass -EFinM.
Qed.
End IndecomposableCurveCell.
