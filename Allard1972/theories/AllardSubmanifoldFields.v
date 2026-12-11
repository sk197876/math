(** Allard (1972), 2.5, printed pp. 422–423; blueprint al:2.5(a), (c), (d)
    and new:charts (smoothness of the tangent projection and of the maps
    of 2.5(c)). The orthogonal projection onto Tan(M, x) is characterised
    by a predicate ([is_submanifold_tangent_projector]); it is unique, it
    exists at each point of a smooth submanifold, and on the domain W of a
    chart it is the value of a map of class infinity on W. The vector
    spaces X(M) and X^perp(M) of 2.5(a) are given by the predicates
    [is_submanifold_tangent_field] and [is_submanifold_normal_field], with
    the support of a map on M taken relative to M, and G_k(M) of 2.5(d) by
    [submanifold_grassmann_bundle]. For an open set U containing M with
    proper inclusion and a smooth vector field g with compact support in U,
    the maps Tan(M, g) and Nor(M, g) of 2.5(c) are characterised by
    [is_submanifold_tangent_part] and [is_submanifold_normal_part]; they
    exist, and they belong to X(M) and X^perp(M) ([allard_2_5_c]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals topology.
From Federer Require Import Hom GrassmannAbbreviations GrassmannSubspaces
  EuclideanInnerProduct InnerNorm HilbertFormCompactness FiniteCoordinates
  NormMetric TangentConeUP NormDifferentialUP NormRegularity
  NormRegularityOperations NormRegularityBilinear NormBoundedBilinearUP
  HomSpaceTopology EuclideanHomInnerCharts EuclideanHomCompositionBound
  FiniteInnerSmoothSubmanifoldUP NormBoundedLinearTopology NormLinearDomainLaws.
From Allard Require Import AllardOrthogonalProjectors AllardGrassmann
  AllardGrassmannSubspaces AllardOrthogonalComplement AllardFirstVariation
  AllardSubmanifoldCharts AllardSubmanifoldProjector.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Evaluation.
Variable R : realType.
Variables p q : nat.

(** Source for [euclidean_hom_evaluation_bounded_bilinear]: the
    evaluation [(f, v) ↦ f(v)] of Hom(R^p, R^q) × R^p in R^q is bilinear
    and |f(v)| <= |f| |v| for the Euclidean norm |f| on Hom(R^p, R^q),
    by Federer 1.7.6, p. 33, and the first inequality of 1.7.9, p. 35.
    Supporting lemma for blueprint new:charts. *)
Lemma euclidean_hom_evaluation_bounded_bilinear :
  norm_bounded_bilinear
    (inner_norm (@euclidean_hom_inner_productP R p q))
    (inner_norm (@euclidean_inner_productP R p))
    (inner_norm (@euclidean_inner_productP R q))
    (fun (f : Hom (R_n R p) (R_n R q)) (v : R_n R p) => f v).
Proof.
split.
- split.
  + by move=> v c f g; exact: hom_addE.
  + move=> f c v w /=; exact: linearP.
- exists 1; split; first exact: ler01.
  move=> f v; rewrite mul1r.
  apply: le_trans (hom_operator_norm_bound (@euclidean_inner_productP R p)
    (@euclidean_inner_productP R q) (@coordinate_basisP R p) f v) _.
  apply: ler_wpM2r; first exact: inner_norm_nonnegative.
  exact: euclidean_operator_le_hilbert_norm.
Qed.

End Evaluation.

Section Fields.
Variable R : realType.
Variables n m : nat.
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation RM d := (real_norm_metric_space (hN d)).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation HN :=
  (inner_norm_real_norm (@euclidean_hom_inner_productP R n n)).
Local Notation Tan M x := (norm_tangent_cone (N n) M x).

(** Source for [is_submanifold_tangent_projector]: Allard 2.3, p. 421,
    and 2.5, p. 422: P is the orthogonal projection of R^n onto the
    m dimensional subspace Tan(M, x), that is, a member of G(n, m) with
    image Tan(M, x). Definition. *)
Definition is_submanifold_tangent_projector (M : set (E n)) (x : E n)
    (P : Hom (E n) (E n)) : Prop :=
  is_orthogonal_projector hBn hbn m P /\
  forall y, (exists z, P z = y) <-> Tan M x y.

(** Source for [submanifold_tangent_projector_unique]: Allard 2.3,
    p. 421: an orthogonal projection is determined by its image. *)
Lemma submanifold_tangent_projector_unique (M : set (E n)) x P Q :
  is_submanifold_tangent_projector M x P ->
  is_submanifold_tangent_projector M x Q -> P = Q.
Proof.
move=> [hP hPi] [hQ hQi].
have hI : orthogonal_projector_image hP = orthogonal_projector_image hQ.
  apply: grassmann_ext=> v; split=> hv.
  - apply/(orthogonal_projector_imageE hQ v); apply/hQi/hPi.
    exact/(orthogonal_projector_imageE hP v).
  - apply/(orthogonal_projector_imageE hP v); apply/hPi/hQi.
    exact/(orthogonal_projector_imageE hQ v).
apply: (etrans (esym (grassmann_projection_image hP))).
by rewrite hI; exact: grassmann_projection_image.
Qed.

(** Source for [submanifold_tangent_projector_local]: blueprint
    new:charts: each point a of a smooth submanifold M has an open
    neighbourhood W with a map P of class infinity on W such that P(x)
    is the orthogonal projection onto Tan(M, x) for x in M intersect W.
    The map P is the projection formula of a chart at a. *)
Theorem submanifold_tangent_projector_local (M : set (E n)) a :
  @is_euclidean_smooth_submanifold R n m M -> M a ->
  exists (W : set (E n)) (P : E n -> Hom (E n) (E n)),
    [/\ W a, @open (RM n) W, norm_class_all_orders (hN n) HN W P &
      forall x, M x -> W x -> is_submanifold_tangent_projector M x (P x)].
Proof.
move=> hM ha.
have [W [Y [phi [psi [hC _]]]]] := submanifold_chart_exists hM ha.
have [Dpsi [P [_ hP hPx]]] := submanifold_chart_tangent_projector_smooth hC.
exists W, P; split.
- exact: submanifold_chart_mem hC.
- exact: submanifold_chart_open_domain hC.
- exact: hP.
- by move=> x hx hw; have [h1 h2 _] := hPx x hx hw; split.
Qed.

(** Source for [submanifold_tangent_projector_exists]: Allard 2.5,
    p. 422: at each point x of a smooth submanifold M the orthogonal
    projection onto Tan(M, x) exists. *)
Theorem submanifold_tangent_projector_exists (M : set (E n)) x :
  @is_euclidean_smooth_submanifold R n m M -> M x ->
  exists P, is_submanifold_tangent_projector M x P.
Proof.
move=> hM hx.
have [W [P [hW _ _ hP]]] := submanifold_tangent_projector_local hM hx.
by exists (P x); exact: hP.
Qed.

(** Source for [submanifold_support]: Allard 2.5, p. 423: the support of
    a map g on M is the closure in M of the set of points of M at which g
    does not vanish. Definition. *)
Definition submanifold_support (M : set (E n)) (g : E n -> E n) : set (E n) :=
  [set x | M x /\ closure [set y : RM n | M y /\ g y <> 0] x].

(** Source for [is_submanifold_vector_field]: Allard 2.5(a), p. 423: a
    smooth map of M into R^n with compact support. Definition. *)
Record is_submanifold_vector_field (M : set (E n)) (g : E n -> E n) : Prop := {
  (** Source for [submanifold_field_smooth]: g is smooth on M. *)
  submanifold_field_smooth : is_submanifold_smooth_map M g;
  (** Source for [submanifold_field_compact]: the support of g is
      compact. *)
  submanifold_field_compact : @compact (RM n) (submanifold_support M g)
}.

(** Source for [is_submanifold_tangent_field]: Allard 2.5(a), p. 423:
    g belongs to X(M) if g is a smooth map of M into R^n with compact
    support and g(x) is in Tan(M, x) for x in M. Definition. *)
Definition is_submanifold_tangent_field (M : set (E n)) (g : E n -> E n) :=
  is_submanifold_vector_field M g /\ forall x, M x -> Tan M x (g x).

(** Source for [is_submanifold_normal_field]: Allard 2.5(a), p. 423:
    g belongs to X^perp(M) if g is a smooth map of M into R^n with compact
    support and g(x) is in Nor(M, x), that is, v • g(x) = 0 for every v
    in Tan(M, x), for x in M. Definition. *)
Definition is_submanifold_normal_field (M : set (E n)) (g : E n -> E n) :=
  is_submanifold_vector_field M g /\
  forall x v, M x -> Tan M x v -> @euclidean_inner_product R n v (g x) = 0.

(** Source for [is_proper_inclusion]: Allard 2.5, p. 422, "the inclusion
    map i : M -> U is proper": M is contained in U, and M intersect K is
    compact for every compact subset K of U. Definition. *)
Definition is_proper_inclusion (M U : set (E n)) : Prop :=
  M `<=` U /\
  forall K : set (RM n), compact K -> K `<=` U -> @compact (RM n) (M `&` K).

(** Source for [is_submanifold_tangent_part]: Allard 2.5(c), p. 423:
    h = Tan(M, g), that is, h(x) is the orthogonal projection of g(x) onto
    Tan(M, x) for x in M. Definition. *)
Definition is_submanifold_tangent_part (M : set (E n)) (g h : E n -> E n) :=
  forall x P, M x -> is_submanifold_tangent_projector M x P -> h x = P (g x).

(** Source for [is_submanifold_normal_part]: Allard 2.5(c), p. 423:
    h = Nor(M, g), that is, h(x) = g(x) - Tan(M, g)(x) for x in M.
    Definition. *)
Definition is_submanifold_normal_part (M : set (E n)) (g h : E n -> E n) :=
  forall x P, M x -> is_submanifold_tangent_projector M x P ->
    h x = g x - P (g x).

(** Source for [submanifold_grassmann_bundle]: Allard 2.5(d), p. 423:
    G_k(M) is the set of pairs (x, S) with x in M, S in G(n, k) and
    im S contained in Tan(M, x). Definition. *)
Definition submanifold_grassmann_bundle k (M : set (E n)) :
    set (E n * projection_grassmann R n k) :=
  [set z | M z.1 /\
    forall y, (exists w, (set_val z.2 : Hom (E n) (E n)) w = y) -> Tan M z.1 y].

(** Source for [submanifold_tangent_part_exists]: Allard 2.5(c),
    p. 423: Tan(M, g) and Nor(M, g) exist for every map g of R^n into
    itself. *)
Theorem submanifold_tangent_part_exists (M : set (E n)) (g : E n -> E n) :
  @is_euclidean_smooth_submanifold R n m M ->
  exists h, is_submanifold_tangent_part M g h /\
    is_submanifold_normal_part M g (fun x => g x - h x).
Proof.
move=> hM.
have hP x : exists P, M x -> is_submanifold_tangent_projector M x P.
  case: (pselect (M x))=> [hx|hx]; last by exists 0.
  by have [P hP] := submanifold_tangent_projector_exists hM hx; exists P.
pose P x := projT1 (cid (hP x)).
have hPx x : M x -> is_submanifold_tangent_projector M x (P x).
  exact: (projT2 (cid (hP x))).
have ht : is_submanifold_tangent_part M g (fun x => P x (g x)).
  move=> x Q hx hQ.
  by rewrite (submanifold_tangent_projector_unique (hPx x hx) hQ).
exists (fun x => P x (g x)); split=> // x Q hx hQ.
by rewrite (ht x Q hx hQ).
Qed.

Section Parts.
Variables (M U : set (E n)) (g : E n -> E n).
Hypothesis hM : @is_euclidean_smooth_submanifold R n m M.
Hypothesis hU : @open (RM n) U.
Hypothesis hMU : is_proper_inclusion M U.
Hypothesis hg : norm_class_all_orders (hN n) (hN n) U g.
Hypothesis hgK : @compact (RM n) (first_variation_support U g).

(** Source for [submanifold_support_proper_bound]: Allard 2.5, p. 423:
    if h vanishes wherever g vanishes on M, then the support of h relative
    to M is compact, because it is a closed subset of the compact set
    M intersect spt g. *)
Lemma submanifold_support_proper_bound (h : E n -> E n) :
  (forall x, M x -> g x = 0 -> h x = 0) ->
  @compact (RM n) (submanifold_support M h).
Proof.
move=> hgh.
have hK := (hMU.2 _ hgK (fun x hx => hx.1)).
have -> : submanifold_support M h =
    (M `&` first_variation_support U g) `&`
    closure [set y : RM n | M y /\ h y <> 0].
  apply/seteqP; split=> x.
  - move=> [hx hcl]; split=> //; split=> //; split; first exact: hMU.1.
    apply: (closureS _ hcl)=> y [hy hhy]; apply/eqP.
    by apply: contra_notN hhy=> /eqP; exact: hgh.
  - by move=> [[hx _] hcl].
exact: (compact_closedI hK (@closed_closure (RM n) _)).
Qed.

(** Source for [submanifold_tangent_part_smooth]: blueprint new:charts:
    near each point a of M, Tan(M, g) agrees on M with the map
    [x ↦ P(x)(g(x))], which is of class infinity on the intersection of
    U with the domain W of the projector P of
    [submanifold_tangent_projector_local] (Federer 3.1.11, p. 220, for the
    bounded bilinear evaluation). *)
Lemma submanifold_tangent_part_smooth (h : E n -> E n) :
  is_submanifold_tangent_part M g h -> is_submanifold_smooth_map M h.
Proof.
move=> hh a ha.
have [W [P [hWa hW hP hPx]]] := submanifold_tangent_projector_local hM ha.
pose O := W `&` U.
have hO : @open (RM n) O := openI hW hU.
have hOint x : O x -> norm_domain_interior (N n) O x.
  move=> hx; apply: (proj2 (@norm_domain_interior_neighbourhood R (E n) (N n)
    (hN n) O x)).
  exact: (open_nbhs_nbhs (conj hO hx)).
exists O, (fun x => P x (g x)); split; first by split=> //; exact: hMU.1.
split.
- move=> k.
  have hPO := norm_class_open_restriction (fun x (hx : O x) => hx.1) hOint
    (hP k).
  have hgO := norm_class_open_restriction (fun x (hx : O x) => hx.2) hOint
    (hg k).
  exact: (norm_class_bilinear (hN n)
    (@euclidean_hom_evaluation_bounded_bilinear R n n) hPO hgO).
- by move=> x hx [hw _]; exact: hh x (P x) hx (hPx x hx hw).
Qed.

(** Source for [allard_2_5_c]: Allard 2.5(c), p. 423; blueprint
    new:charts: Tan(M, g) belongs to X(M) and Nor(M, g) belongs to
    X^perp(M). *)
Theorem allard_2_5_c (h k : E n -> E n) :
  is_submanifold_tangent_part M g h -> is_submanifold_normal_part M g k ->
  is_submanifold_tangent_field M h /\ is_submanifold_normal_field M k.
Proof.
move=> hh hk.
have hkE x : M x -> k x = g x - h x.
  move=> hx; have [P hP] := submanifold_tangent_projector_exists hM hx.
  by rewrite (hk x P hx hP) (hh x P hx hP).
have hhs := submanifold_tangent_part_smooth hh.
split; split.
- split=> //; apply: submanifold_support_proper_bound=> x hx hg0.
  have [P hP] := submanifold_tangent_projector_exists hM hx.
  by rewrite (hh x P hx hP) hg0 linear0.
- move=> x hx; have [P [hPo hPi]] := submanifold_tangent_projector_exists hM hx.
  by rewrite (hh x P hx (conj hPo hPi)); apply/hPi; exists (g x).
- split.
  + move=> a ha; have [W [G [hWa [hG hGE]]]] := hhs a ha.
    pose O := W `&` U.
    have hOint x : O x -> norm_domain_interior (N n) O x.
      move=> [hx hx']; apply: norm_domain_intersection_interior.
      * have hc := norm_class_continuous (hG 0%N); exact: (@hc x hx).1.
      * have hc := norm_class_continuous (hg 0%N); exact: (@hc x hx').1.
    exists O, (fun x => g x - G x); split; first by split=> //; exact: hMU.1.
    split.
    * move=> j; apply: norm_class_subtract.
      - exact: norm_class_open_restriction (fun x (hx : O x) => hx.2) hOint
          (hg j).
      - exact: norm_class_open_restriction (fun x (hx : O x) => hx.1) hOint
          (hG j).
    * by move=> x hx [hw _]; rewrite (hkE x hx) (hGE x hx hw).
  + apply: submanifold_support_proper_bound=> x hx hg0.
    have [P hP] := submanifold_tangent_projector_exists hM hx.
    by rewrite (hkE x hx) (hh x P hx hP) hg0 linear0 subrr.
- move=> x v hx hv.
  have [P [hPo hPi]] := submanifold_tangent_projector_exists hM hx.
  rewrite (hk x P hx (conj hPo hPi)).
  have [w <-] := (hPi v).2 hv.
  have h0 := orthogonal_projector_perp_orthogonal hPo w (g x).
  by rewrite orthogonal_projector_perpE in h0.
Qed.

End Parts.
End Fields.
