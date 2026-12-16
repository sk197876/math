(** MK2, Lemma 8.2(u)(a), pp. 35 and 37. The graph w = p^* + q^* o u
    of a map u of class one over the plane T has tangent planes
    Tan(Sigma, w(x)) whose orthogonal projections differ from that of T
    by less than (8m)^(-1/2) gamma in the operator norm and by less than
    gamma/2 in the Hilbert norm. The proof applies Kolasiński (2017),
    Remark 4.2 and Corollary 4.3, the Lipschitz bound for Du and the
    projection-norm comparison 8.2(3) (Allard 8.9(1)(2)(3)).

    The adapted projections of 8.2(ii) are given with their adjoints
    j = p^* and k = q^*. The maps j and k are orthogonal injections,
    im j is the fixed set of T and im k is its kernel, which is the
    orthogonal complement of im T. The orthogonal projection onto a plane A is the
    orthogonal projector of rank m with fixed set A, chosen by
    [mk2_plane_projection]; for the tangent planes of the graph it exists
    by [mk2_graph_tangent_plane]. The class-one hypothesis is Federer
    3.1.1, which includes that every point of W is interior to W. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals topology lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct InnerProductUP InnerNorm RealNormUP FiniteCoordinates
  EuclideanHomOperator HomInner HomSpaceTopology AdjointUP AdjointLaws
  AdjointCriteria OrthogonalMaps NormDifferentialUP NormClassOneUP TangentConeUP
  SectionTangentImage NormFiniteLinearBound FiniteNormLinearRangeClosed
  CriticalLocalDerivativeBound HilbertFormCompactness.
From Allard Require Import AllardOrthogonalProjectors AllardProjectionGapDecomposition
  AllardGrassmann.
From Kolasinski2017 Require Import GraphSlopeProjection GraphTangentCoordinates
  GraphTangentRemainder.
From MK2 Require Import ProjectionHilbertTilt GraphTiltProjection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Section8GraphTangentAngle.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation Z := (R_n R (n-m)).
Local Notation H := (Hom E E).
Local Notation P := (@euclidean_inner_product R n).
Local Notation B := (@euclidean_inner_product R m).
Local Notation C := (@euclidean_inner_product R (n-m)).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hC := (@euclidean_inner_productP R (n-m)).
Local Notation bP := (@coordinate_basisP R n).
Local Notation bB := (@coordinate_basisP R m).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation NZ := (inner_norm hC).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation OW := (@euclidean_operator_norm R m (n-m)).
Local Notation Hilbert := (hom_norm hP hP bP).
Local Notation proj := (is_orthogonal_projector hP bP m).
Local Notation Tan S a := (norm_tangent_cone N S a).

(** Source for [mk2_plane_projection]: MK2, notation of §2 and
    Lemma 8.2(u), p. 35: the orthogonal projection onto an m-plane,
    here the orthogonal projector of rank m whose fixed set is the
    given set, when it exists. Definition. *)
Definition mk2_plane_projection (A : set E) : H :=
  xget 0 [set S : H | proj S /\ forall z, S z = z <-> A z].

Lemma mk2_plane_projectionP (A : set E) (S : H) :
  proj S -> (forall z, S z = z <-> A z) ->
  proj (mk2_plane_projection A) /\
  forall z, mk2_plane_projection A z = z <-> A z.
Proof.
move=> hS hA.
exact: (@xgetPex _ 0 [set S : H | proj S /\ forall z, S z = z <-> A z]
  (ex_intro _ S (conj hS hA))).
Qed.

(** Source for [mk2_adapted_projections]: MK2, Lemma 8.2(ii), p. 34:
    p in O^*(n,m), im p^* = T, q in O^*(n,n-m), im q^* = T^perp, with
    j = p^* and k = q^*. Definition. *)
Definition mk2_adapted_projections (T : H) (p : Hom E Y) (q : Hom E Z)
    (j : Hom Y E) (k : Hom Z E) : Prop :=
  [/\ is_orthogonal_map B P (hom_as_linear j) /\
        is_adjoint B P (hom_as_linear j) (hom_as_linear p),
      is_orthogonal_map C P (hom_as_linear k) /\
        is_adjoint C P (hom_as_linear k) (hom_as_linear q),
      (forall z, T z = z <-> range j z) &
      (forall z, T z = 0 <-> range k z)].

Lemma mk2_adapted_projections_graph_coordinates (T : H) p q j k :
  proj T -> mk2_adapted_projections T p q j k ->
  kolasinski_2017_graph_coordinates p j k T.
Proof.
move=> hT [[hj hpj] [hk hqk] image_j kernel_T].
have cancel_j : cancel j p := (orthogonal_iff_adjoint_left_inverse hB hpj).1 hj.
have pk z : p (k z) = 0.
  apply: (@inner_vectors_ext R Y B hB)=> y.
  change (B y (hom_as_linear p (k z)) = B y 0).
  rewrite hpj (bil0r (inner_bilinear hB)).
  have fixed : T (j y) = j y by apply/image_j; exists y.
  have zero : T (k z) = 0 by apply/kernel_T; exists z.
  change (P (j y) (k z) = 0).
  by rewrite -fixed (orthogonal_projector_symmetric hT) zero
    (bil0r (inner_bilinear hP)).
split=> //.
- apply: hom_ext=> z; rewrite hom_compE.
  have [y _ hy] := (image_j (T z)).1 (orthogonal_projector_idempotent hT z).
  have rest : T (z - T z) = 0.
    by rewrite (linB (hom_linear T)) (orthogonal_projector_idempotent hT) subrr.
  have [v _ hv] := (kernel_T (z - T z)).1 rest.
  have split_z : z = j y + k v by rewrite hy hv addrC subrK.
  by rewrite {2}split_z (linD (hom_linear p)) pk addr0 cancel_j hy.
- by move=> x; exact: (orthogonal_map_norm hB hP hj).
- by move=> z; exact: (orthogonal_map_norm hC hP hk).
Qed.

Lemma mk2_adapted_projections_base_bound (T : H) p q j k :
  proj T -> mk2_adapted_projections T p q j k -> forall z, NY (p z) <= N z.
Proof.
move=> hT adapted z.
have [_ T_jp norm_j _ _] := mk2_adapted_projections_graph_coordinates hT adapted.
rewrite -norm_j -hom_compE -T_jp.
exact: (allard_projector_nonexpansion (orthogonal_projector_idempotent hT)
  (orthogonal_projector_symmetric hT) z).1.
Qed.

(** Source for [mk2_graph_tangent_plane]: MK2, Lemma 8.2(u), p. 35:
    Tan(Sigma, w(x)) is the m-plane im Dw(x), Federer 3.1.21, so that its
    orthogonal projection exists. Supporting lemma. *)
Lemma mk2_graph_tangent_plane (T : H) p q j k (W : set Y) (u : Y -> Z)
    (Du : Y -> Hom Y Z) x :
  proj T -> mk2_adapted_projections T p q j k ->
  is_norm_class_one_field NY NZ W u Du -> W x ->
  let w := kolasinski_2017_4_1_graph j k u in
  let Pt := mk2_plane_projection (Tan (w @` W) (w x)) in
  [/\ proj Pt, forall z, Pt z = z <-> Tan (w @` W) (w x) z &
    forall z, Pt z = z <-> range (kolasinski_2017_graph_linear j k (Du x)) z].
Proof.
move=> hT adapted field_u Wx w Pt.
have coordinates := mk2_adapted_projections_graph_coordinates hT adapted.
have [cancel_j _ _ _ pk] := coordinates.
have differential := norm_class_one_differential field_u Wx.
pose L := kolasinski_2017_graph_linear j k (Du x).
have tangent : Tan (w @` W) (w x) = range L.
  apply: (@norm_section_tangent_image R Y E NY N (inner_norm_real_norm hB)
    (inner_norm_real_norm hP) W w x L p).
  - exact: kolasinski_2017_graph_has_differential coordinates differential.
  - exact: (@norm_finite_linear_bounded R E Y N NY (inner_norm_real_norm hP)
      (inner_norm_real_norm hB) n _ bP p).
  - by move=> y _; exact: kolasinski_2017_graph_base u coordinates y.
  - exact: (@finite_norm_linear_range_closed R Y E N (inner_norm_real_norm hP)
      n _ bP L).
have cancel_L : cancel L p.
  by move=> y; rewrite /L /kolasinski_2017_graph_linear hom_addE hom_compE
    (linD (hom_linear p)) cancel_j pk addr0.
have [S [hS S_range]] := @mk2_injective_range_projector R n m L
  (can_inj cancel_L).
have [hPt Pt_fixed] : proj Pt /\ forall z, Pt z = z <-> Tan (w @` W) (w x) z.
  by apply: (mk2_plane_projectionP (S := S) hS)=> z; rewrite tangent; exact: S_range.
by split=> // z; rewrite -tangent.
Qed.

(** Source for [mk2_graph_tangent_projection_gap]: the tangent planes of
    the graph depend continuously on x, ||P_x - P_y|| <= ||Du(x) - Du(y)||,
    MK2, Corollary 5.5 (first inequality of its proof), as used for the
    measurability of the integrands in 8.2(u)(b)(c). Supporting lemma. *)
Lemma mk2_graph_tangent_projection_gap (T : H) p q j k (W : set Y) (u : Y -> Z)
    (Du : Y -> Hom Y Z) x y :
  proj T -> mk2_adapted_projections T p q j k ->
  is_norm_class_one_field NY NZ W u Du -> W x -> W y ->
  ON (mk2_plane_projection (Tan (kolasinski_2017_4_1_graph j k u @` W)
        (kolasinski_2017_4_1_graph j k u x)) -
      mk2_plane_projection (Tan (kolasinski_2017_4_1_graph j k u @` W)
        (kolasinski_2017_4_1_graph j k u y))) <= OW (Du x - Du y).
Proof.
move=> hT adapted field_u Wx Wy.
have coordinates := mk2_adapted_projections_graph_coordinates hT adapted.
have [cancel_j _ _ norm_k pk] := coordinates.
pose L a := kolasinski_2017_graph_linear j k (Du a).
have cancel_L a : cancel (L a) p.
  by move=> v; rewrite /L /kolasinski_2017_graph_linear hom_addE hom_compE
    (linD (hom_linear p)) cancel_j pk addr0.
have [hx _ Px] := mk2_graph_tangent_plane hT adapted field_u Wx.
have [hy _ Py] := mk2_graph_tangent_plane hT adapted field_u Wy.
apply: le_trans (mk2_5_5_graph_projection_gap (cancel_L x)
  (mk2_adapted_projections_base_bound hT adapted) hx hy Px Py) _.
apply: hom_operator_norm_least; first exact: hom_operator_norm_nonnegative.
move=> v.
have difference : (L x - L y) v = k ((Du x - Du y) v).
  rewrite (linB (hom_eval_linear v)) (linB (hom_eval_linear v) (Du x) (Du y)).
  rewrite /L /kolasinski_2017_graph_linear !hom_addE !hom_compE.
  by rewrite (linB (hom_linear k)) opprD addrACA subrr add0r.
rewrite difference norm_k.
exact: hom_operator_norm_bound.
Qed.

(** Source for [mk2_8_2_u_a]: MK2, Lemma 8.2(u)(a), pp. 35 and 37:
    ||T_nat - Tan(Sigma, w(x))_nat|| < (8m)^(-1/2) gamma and
    |T_nat - Tan(Sigma, w(x))_nat| < gamma/2 for x in W, by Kolasiński
    (2017), Remark 4.2 and Corollary 4.3, and 8.2(3). Direct formalisation. *)
Theorem mk2_8_2_u_a (T : projection_grassmann R n m) (p : Hom E Y) (q : Hom E Z)
    (j : Hom Y E) (k : Hom Z E) (W : set Y) (u : Y -> Z) (gamma : R) :
  (0 < m)%N -> 0 < gamma -> mk2_adapted_projections (set_val T) p q j k ->
  norm_class_one NY NZ W u ->
  (forall x y, W x -> W y ->
    NZ (u x - u y) <= (Num.sqrt (8 * m%:R))^-1 * gamma * NY (x - y)) ->
  let w x := j x + k (u x) in
  let Sigma := w @` W in
  forall x, W x ->
    ON (set_val T - mk2_plane_projection (Tan Sigma (w x))) <
      (Num.sqrt (8 * m%:R))^-1 * gamma /\
    Hilbert (set_val T - mk2_plane_projection (Tan Sigma (w x))) < gamma / 2.
Proof.
move=> m_pos gamma_pos adapted [Du field_u] lipschitz_u w Sigma x Wx.
pose c := (Num.sqrt (8 * m%:R))^-1 * gamma.
have eight_m_pos : 0 < 8 * m%:R :> R by rewrite mulr_gt0 ?ltr0n.
have c_pos : 0 < c by rewrite mulr_gt0 ?invr_gt0 ?sqrtr_gt0.
have hT := projection_grassmannP T.
have coordinates := mk2_adapted_projections_graph_coordinates hT adapted.
have differential := norm_class_one_differential field_u Wx.
pose Pt := mk2_plane_projection (Tan Sigma (w x)).
have [hPt Pt_fixed _] := mk2_graph_tangent_plane hT adapted field_u Wx.
have in_Sigma : Sigma (w x) by exists x.
have sub_graph : Sigma `<=` kolasinski_2017_4_1_graph j k u @` W by [].
have differential_base : has_norm_differential NY NZ W u (p (w x)) (Du x).
  by rewrite (kolasinski_2017_graph_base u coordinates x).
have [angle _] := kolasinski_2017_4_3 hPt hT coordinates in_Sigma sub_graph
  Pt_fixed differential_base.
have slope : OW (Du x) <= c.
  apply: hom_operator_norm_least; first exact: ltW c_pos.
  exact: (critical_local_lipschitz_differential_bound (inner_norm_real_norm hB)
    (inner_norm_real_norm hC) differential (norm_differential_interior differential)
    lipschitz_u).
have slope_nonnegative := hom_operator_norm_nonnegative hB hC bB (Du x).
have gap : ON (Pt - set_val T)^+2 <= c^+2/(1+c^+2).
  rewrite angle.
  exact: kolasinski_2017_slope_fraction slope_nonnegative (ltW c_pos) slope.
have fraction_lt : c^+2/(1+c^+2) < c^+2.
  have c2 : 0 < c^+2 by rewrite exprn_gt0.
  rewrite ltr_pdivrMr; last by rewrite ltr_wpDr ?ltr01 ?ltW.
  by rewrite mulrDr mulr1 ltrDl mulr_gt0.
have operator_square : ON (set_val T - Pt)^+2 < c^+2.
  have symmetric : ON (set_val T - Pt) = ON (Pt - set_val T) :=
    hom_operator_norm_distC hP hP bP (set_val T) Pt.
  by rewrite symmetric; exact: le_lt_trans gap fraction_lt.
split.
  by rewrite -(@ltr_pXn2r R 2%N isT _ _ (hom_operator_norm_nonnegative hP hP bP _)
    (ltW c_pos)).
have hilbert := mk2_8_2_projector_hilbert_bound hT hPt.
have c_square : 2 * m%:R * c^+2 = (gamma / 2)^+2.
  rewrite /c exprMn exprVn sqr_sqrtr ?(ltW eight_m_pos) //.
  have m_neq0 : (m%:R : R) != 0 by rewrite pnatr_eq0 -lt0n.
  by field.
have bound : Hilbert (set_val T - Pt)^+2 < (gamma / 2)^+2.
  rewrite -c_square; apply: le_lt_trans hilbert _.
  by rewrite ltr_pM2l ?mulr_gt0 ?ltr0n.
have half_nonnegative : 0 <= gamma / 2 by rewrite divr_ge0 ?ltW.
by rewrite -(@ltr_pXn2r R 2%N isT _ _ (inner_norm_nonnegative _ _) half_nonnegative).
Qed.

End Section8GraphTangentAngle.
