(** MK2, Remark 5.2. The class-two tangent graph in the coordinates
    supplied by the inverse function theorem has the stated slope and
    curvature bounds. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal ereal lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP FiniteCoordinates EuclideanHomOperator
  NormRegularity NormClassOneUP NormClassOneActualField NormDiffeomorphismUP
  NormDifferentialUP TangentConeUP AdjointUP.
From Allard Require Import AllardOrthogonalProjectors AllardFiniteSecondFundamentalForm.
From MK2 Require Import ShapeOperatorContraction.
From MK2 Require Import RegraphCoordinates RegraphActualSecondField
  RegraphLocalBounds RegraphSlopeConstants RegraphOrigin.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegraphTangentGraph.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation IP := (@euclidean_inner_product R n).
Local Notation IB := (@euclidean_inner_product R m).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation J := (Hom Y X).
Local Notation H := (Hom X X).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation hNY := (inner_norm_real_norm hB).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation OYY := (@euclidean_operator_norm R m m).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation proj := (is_orthogonal_projector hP (@coordinate_basisP R n) m).

Theorem mk2_5_2_class_two_tangent_graph (f : Y -> X) (D : Y -> J)
    (P Q : H) (p q : Hom X Y) (j k : J) (gamma s : R) :
  norm_class hNY hN setT f 2%N -> (forall x, has_norm_differential NY N setT f x (D x)) ->
  f 0 = 0 -> cancel f p -> cancel j p ->
  proj P -> proj Q -> P = hom_comp j p -> Q = hom_comp k q ->
  (forall z, Q z = z <-> range (D 0) z) ->
  (forall u, N (j u) = NY u) -> (forall u, N (k u) = NY u) ->
  is_adjoint IB IP (hom_as_linear k) (hom_as_linear q) ->
  0<=gamma<1 -> 0<s ->
  (forall u v, N ((f u-j u)-(f v-j v))<=gamma*NY (u-v)) ->
  (forall u v, OJ ((D u-j)-(D v-j))<=s^-1*NY (u-v)) ->
  exists r (G : Y -> Y) (DG : Y -> Hom Y Y) (K : Y -> Hom Y J),
    let F x := q (f x) in let U := [set x : Y | NY (x-0)<r] in let V := F @` U in
    let g y := f (G y) in let E y := hom_comp (D (G y)) (DG y) in
    let L y := hom_comp (Id-Q) (hom_comp (D (G y)) (hom_comp (DG y) q)) in
    let C := mk2_regraph_slope_bound gamma in
    let B0 := (1+gamma^+2)/(s*(1-gamma^+2)^+2) in
    [ /\ 0<r, is_norm_diffeomorphism hNY hNY U V F G 2%N, f @` U = g @` V,
      norm_class hNY hN V g 2%N &
      (forall x, has_norm_differential NY OJ setT D x (K x)) /\
      (forall y, V y -> has_norm_differential NY N V g y (E y) /\
        OJ (E y-k)<=C /\ ON (L y)<=C) /\
      (forall y, V y -> exists B : Hom Y J,
        has_norm_differential NY OJ V E y B /\
        (forall u v, B v u = (Id-Q-L y) (K (G y) (DG y v) (DG y u))) /\
        (forall u v, N (B v u)<=((1+C)*(1+gamma^+2)/(s*(1-gamma^+2)^+2))*(NY u*NY v))) /\
      L 0 = 0 /\ exists (B : Hom Y J) (b : X -> X -> X),
        has_norm_differential NY OJ V E 0 B /\
        is_local_second_fundamental_form (f @` setT) 0 b /\
        (forall u v, b (k u) (k v) = B v u) /\
        mk2_second_fundamental_form_norm (norm_tangent_cone N (f @` setT) 0) b =
          mk2_regraph_bilinear_norm B /\
        (mk2_regraph_bilinear_norm B<=B0%:E)%E ].
Proof.
move=> hC2 hD hf hp hj hP0 hQ0 hPj hQj hIm hJ hK hQAdj hGamma hs hLip hLipD.
have hDf := @norm_class_one_actual_field R Y X NY N hNY hN setT f D
  ((norm_class_firstP hNY hN setT f).1 (norm_class_lower (leqW (leqnn 1%N)) hC2))
  (fun x _=>hD x).
have [r [G [DG [hr [hG hDG hg hImg [hInv [hV0 hG0 hE0 hE00]]]]]]] :=
  @mk2_5_2_regraph_coordinates R n m f D p q k Q 2%N
    (leqW (leqnn 1%N)) hC2 hDf hf hp hQj hIm.
have [K hD2] := @mk2_5_2_actual_second_field R m n setT f D hC2 (fun z _=>hD z).
pose V := (fun x=>q (f x)) @` [set x : Y | NY (x-0)<r].
pose C := mk2_regraph_slope_bound gamma.
pose L y := hom_comp (Id-Q) (hom_comp (D (G y)) (hom_comp (DG y) q)).
have hSlope y (hy : V y) := @mk2_5_2_tangent_graph_slope R n m f D P Q p q j k gamma
  hP0 hQ0 hGamma hPj hQj hj hp hJ hK hIm hD hLip (G y) (DG y) ((hInv y hy).1.2).
have hDL u v : OJ (D u-D v)<=s^-1*NY (u-v).
  by move: (hLipD u v); rewrite opprB addrA subrK.
have hSecond := @mk2_5_2_tangent_graph_curvature R n m V G D DG K Q q k gamma s
  hQ0 hQj hGamma hs (fun y hy=>(hInv y hy).1) (fun y hy=>norm_class_one_differential hDG hy)
  (fun x=>hD2 x Logic.I) hDL (fun y hy=>let: And3 a _ c := hSlope y hy in conj a c).
exists r,G,DG,K; split=> //; split; first by move=> x; exact: hD2 x Logic.I.
split; last split.
- move=> y hy; split; first exact (hInv y hy).2.
  have [_ h1 h2] := hSlope y hy; by split.
- move=> y hy; have [B [hB [hEq [hBnd _]]]] := hSecond y hy.
  by exists B.
- have [B [hB [_ [_ hBnd]]]] := hSecond 0 hV0.
  have hQfix u : Q (D (G 0) u) = D (G 0) u by rewrite hG0; apply/hIm; exists u.
  have [hL0 hB0] := hBnd hQfix; split; first exact hL0.
  have hB0p : 0<=(1+gamma^+2)/(s*(1-gamma^+2)^+2).
    apply: divr_ge0; first exact: addr_ge0 ler01 (sqr_ge0 _).
    exact: mulr_ge0 (ltW hs) (sqr_ge0 _).
  have [b [hb [hbE [hbN hbB]]]] := @mk2_5_2_second_fundamental_form_origin R n m
    V f G D DG B p q j k _ hC2 hf hG0 hV0 hj hp hJ hK hQAdj hD
    (fun y hy=>(hInv y hy).1) hE0 (hInv 0 hV0).2 hB hB0p hB0.
  by exists B,b.
Qed.
End RegraphTangentGraph.
