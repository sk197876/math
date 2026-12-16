(** MK2, proof of Lemma 8.2(u)(b)(c), pp. 37–38. The integrands of
    8.2(u) involve the field [xi -> Tan(Sigma, w(p(xi)))_nat], which is
    defined where p(xi) lies in W. Composing p with the radial retraction
    phi of R^m onto B(0, c), Federer 5.2.12, gives a field on all of R^n
    that is continuous, takes values in the orthogonal projectors of rank
    m, and agrees with the original field where |p(xi)| <= c. Here c = 8s
    in the application, and the integrals of 8.2(u) only involve points
    xi with |p(xi)| <= 8s. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals topology lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct InnerProductUP InnerNorm InnerMetric RealNormUP
  FiniteCoordinates EuclideanHomOperator HomInner HomSpaceTopology NormDifferentialUP
  NormClassOneUP TangentConeUP HilbertFormCompactness RadialHolderExtension.
From Allard Require Import AllardOrthogonalProjectors AllardHomInnerProduct.
From Kolasinski2017 Require Import GraphSlopeProjection GraphTangentCoordinates.
From MK2 Require Import Section8GraphTangentAngle.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Section8GraphTangentField.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation Z := (R_n R (n-m)).
Local Notation H := (Hom E E).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hC := (@euclidean_inner_productP R (n-m)).
Local Notation bP := (@coordinate_basisP R n).
Local Notation bB := (@coordinate_basisP R m).
Local Notation Q := (hom_inner_productP hP hP bP).
Local Notation X := (inner_metric_space hP).
Local Notation HY := (inner_metric_space Q).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation NZ := (inner_norm hC).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OW := (@euclidean_operator_norm R m (n-m)).
Local Notation Hilbert := (hom_norm hP hP bP).
Local Notation proj := (is_orthogonal_projector hP bP m).
Local Notation Tan S a := (norm_tangent_cone N S a).

(** Source for [mk2_retracted_tangent_field]: the field
    xi -> Tan(Sigma, w(p(xi)))_nat of MK2, Lemma 8.2(u)(b)(c), p. 35,
    precomposed with the radial retraction onto B(0, c) of
    Federer 5.2.12, p. 550. Definition. *)
Definition mk2_retracted_tangent_field (p : Hom E Y) (j : Hom Y E) (k : Hom Z E)
    (u : Y -> Z) (W : set Y) (c : R) (xi : E) : H :=
  mk2_plane_projection m (Tan (kolasinski_2017_4_1_graph j k u @` W)
    (kolasinski_2017_4_1_graph j k u (radial_retraction c (p xi)))).

Variables (T : H) (p : Hom E Y) (q : Hom E Z) (j : Hom Y E) (k : Hom Z E).
Variables (W : set Y) (u : Y -> Z) (Du : Y -> Hom Y Z) (c : R).
Hypotheses (hT : proj T) (adapted : mk2_adapted_projections T p q j k).
Hypothesis field_u : is_norm_class_one_field NY NZ W u Du.
Hypothesis positive_c : 0 < c.
Hypothesis ball_in_W : forall y, NY y <= c -> W y.

Local Notation tau := (mk2_retracted_tangent_field p j k u W c).

Lemma mk2_retracted_tangent_field_base xi : W (radial_retraction c (p xi)).
Proof. exact: ball_in_W (radial_retraction_ball positive_c _). Qed.

Lemma mk2_retracted_tangent_field_projector xi : proj (tau xi).
Proof.
by have [] := mk2_graph_tangent_plane hT adapted field_u
  (mk2_retracted_tangent_field_base xi).
Qed.

(** Source for [mk2_retracted_tangent_field_agreement]: the retraction is
    the identity on B(0, c), Federer 5.2.12, p. 550. Supporting lemma. *)
Lemma mk2_retracted_tangent_field_agreement xi : NY (p xi) <= c ->
  tau xi = mk2_plane_projection m (Tan (kolasinski_2017_4_1_graph j k u @` W)
    (kolasinski_2017_4_1_graph j k u (p xi))).
Proof.
by move=> inside; rewrite /mk2_retracted_tangent_field radial_retraction_inner.
Qed.

(** Source for [mk2_retracted_tangent_field_continuous]: continuity of
    the tangent planes of the graph of a map of class one, from
    [mk2_graph_tangent_projection_gap] and Federer 3.1.1, p. 210, and
    Lip(phi) = 1, Federer 5.2.12, p. 550. Supporting lemma. *)
Lemma mk2_retracted_tangent_field_continuous :
  continuous (fun xi : X => (tau xi : HY)).
Proof.
move=> xi U hU.
have [e positive_e in_U] :=
  proj1 (metricType_numDomainType.nbhs_mdistP (tau xi : HY) U) hU.
pose y0 := radial_retraction c (p xi).
have W0 : W y0 := mk2_retracted_tangent_field_base xi.
have sqrt_n := sqrtr_ge0 (n%:R : R).
pose e1 := e / (Num.sqrt n%:R + 1).
have positive_e1 : 0 < e1 by rewrite divr_gt0 // ltr_wpDl.
have [d [positive_d near]] := norm_class_one_continuity field_u W0 positive_e1.
apply: (proj2 (metricType_numDomainType.nbhs_mdistP xi _)).
exists d => // xi' close_xi.
apply: in_U.
pose y1 := radial_retraction c (p xi').
have W1 : W y1 := mk2_retracted_tangent_field_base xi'.
have close_y : NY (y1 - y0) < d.
  apply: le_lt_trans (radial_retraction_lipschitz positive_c _ _) _.
  rewrite -(linB (hom_linear p)).
  apply: le_lt_trans (mk2_adapted_projections_base_bound hT adapted _) _.
  by rewrite -inner_normN opprB; exact: close_xi.
have shifted : W (y0 + (y1 - y0)) by rewrite addrC subrK.
have derivative : OW (Du y1 - Du y0) <= e1.
  apply: hom_operator_norm_least; first exact: ltW positive_e1.
  move=> v; have bound := near (y1 - y0) shifted close_y v.
  by rewrite [y0 + _]addrC subrK in bound.
have gap := mk2_graph_tangent_projection_gap hT adapted field_u W0 W1.
have symmetric : OW (Du y0 - Du y1) = OW (Du y1 - Du y0) :=
  hom_operator_norm_distC hB hC bB (Du y0) (Du y1).
rewrite symmetric in gap.
change (Hilbert (tau xi - tau xi') < e).
apply: le_lt_trans (allard_2_2_norm_comparison hP hP bP _).2 _.
apply: le_lt_trans (ler_wpM2l sqrt_n (le_trans gap derivative)) _.
rewrite /e1 mulrA ltr_pdivrMr ?ltr_wpDl //.
by rewrite mulrDr mulr1 [Num.sqrt _ * e]mulrC ltrDl.
Qed.

End Section8GraphTangentField.
