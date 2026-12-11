(** Giusti (2003), section 8.5 and Theorem 10.3. Pull a
    smooth compact test back by the orthogonal coordinates,
    including its actual differential. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanOrthogonalAdjointInverse
  EuclideanRectangularAdjoint OrthogonalMaps InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP NormDifferentialLocal NormDifferentialDirectional NormDifferentialChain
  NormClassOneUP NormClassOneLinear NormRegularity NormRegularityOperations
  CurrentMapDifferential MetricLipschitzCompactImage LipschitzUP EllipticSystemForms.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryOrthogonalTest.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation dot := (@euclidean_inner_product R m).
Variable Q : Hom X X.
Hypothesis hQ : is_orthogonal_map dot dot (hom_as_linear Q).
Local Notation inv := (euclidean_rectangular_adjoint Q).
Local Notation d S f := (@current_map_differential R m k S f).
Variable U : set E.
Local Notation V := [set x : E | U (Q x)].
Hypothesis hV : forall x, V x -> norm_domain_interior NX V x.

Theorem giusti_10_3_orthogonal_system_test (theta : X -> Y) :
  is_elliptic_system_test U theta ->
  let phi x := theta (Q x) in
  is_elliptic_system_test V phi /\
  forall x, V x -> d V phi x = hom_comp (d U theta (Q x)) Q.
Proof.
move=> hTheta phi.
have hQN x : NX (Q x) = NX x :=
  @orthogonal_map_norm R X X dot dot hX hX (hom_as_linear Q) hQ x.
have hIn x (hx : V x) : V x /\ U (Q x) := conj hx hx.
have hBQ : norm_bounded_linear NX NX Q.
  exists 1; split; first exact: ler01.
  by move=> x; rewrite mul1r hQN.
have hPhi : is_elliptic_system_test V phi.
  split.
  - move=> j.
    have hQj := @norm_class_linear R X X NX NX GX GX V Q j hV hBQ.
    have hC := @norm_class_composition R X X Y NX NX NY GX GX GY V U Q theta j hQj (hTheta.1 j).
    exact: (@norm_class_open_restriction R X Y NX NY GX GY _ V phi j hIn hV hC).
  have [K [hK [hKU hOff]]] := hTheta.2.
  have hInv := @euclidean_orthogonal_adjoint_cancel_reverse R m Q hQ.
  have hInvQ := @euclidean_orthogonal_adjoint_cancel R m Q hQ.
  have hInvO := @euclidean_orthogonal_adjoint_orthogonal R m Q hQ.
  have hKL : is_metric_lipschitz (K : set E) (inv : E -> E).
    exists 1; split; first exact: ltr01.
    split; first exact: ler01.
    move=> x y _ _; rewrite !inner_metric_distanceE mul1r.
    have eB : inv x-inv y = inv (x-y) := esym (linearB (hom_as_linear inv) x y).
    rewrite eB.
    change (is_true (NX (hom_as_linear inv (x-y)) <= NX (x-y))).
    by rewrite (@orthogonal_map_norm R X X dot dot hX hX (hom_as_linear inv) hInvO).
  have hKC := @metric_lipschitz_compact_image R E E K inv hK hKL.
  exists ((inv : E -> E) @` K); split.
  - exact: hKC.
  split.
  - by move=> x [y hy <-]; change (U (Q (inv y))); rewrite hInv; exact: hKU y hy.
  move=> x hx; apply: hOff=> hQx; apply: hx.
  by exists (Q x); [exact: hQx | exact: hInvQ x].
split=> // x hx.
have hQd := @norm_class_one_linear_field R X X NX NX GX GX V Q hV hBQ.
have hTd := @current_map_differential_actual R m k U theta hTheta.1 (Q x) hx.
have hD := @norm_differential_chain R X X Y NX NX NY GX GX GY V U Q theta x Q
  (d U theta (Q x)) (norm_class_one_differential hQd hx) hTd.
have hDr := @norm_differential_restrict R X Y NX NY (fun y => V y /\ U (Q y)) V phi x
  (hom_comp (d U theta (Q x)) Q) hIn (@hV x hx) hD.
exact: (@current_map_differential_unique R m k V phi x _ hDr).
Qed.
End BoundaryOrthogonalTest.
