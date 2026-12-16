(** MK2, Remark 5.2. The Hessian at the origin represents the
    second fundamental form isometrically in the tangent coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP EuclideanHomOperator NormDifferentialUP
  NormRegularity TangentConeUP AdjointUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import ShapeOperatorContraction.
From MK2 Require Import RegraphSectionChart RegraphSecondFundamental.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegraphOrigin.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation P := (@euclidean_inner_product R n).
Local Notation B := (@euclidean_inner_product R m).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation J := (Hom Y X).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation hNY := (inner_norm_real_norm hB).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation Tan M z := (norm_tangent_cone N M z).

Definition mk2_regraph_bilinear_norm (K : Hom Y J) : \bar R :=
  ereal_sup [set t | t=0%E \/ exists u v, NY u = 1 /\ NY v = 1 /\ t=(N (K v u))%:E].

Theorem mk2_5_2_second_fundamental_form_origin (V : set Y) (f : Y -> X) (G : Y -> Y)
    (D : Y -> J) (DG : Y -> Hom Y Y) (K : Hom Y J) (p q : Hom X Y) (j k : J) (C : R) :
  norm_class hNY hN setT f 2%N -> f 0=0 -> G 0=0 -> V 0 ->
  cancel j p -> cancel f p -> (forall u, N (j u)=NY u) -> (forall u, N (k u)=NY u) ->
  is_adjoint B P (hom_as_linear k) (hom_as_linear q) ->
  (forall z, has_norm_differential NY N setT f z (D z)) ->
  (forall y, V y -> cancel (hom_comp q (D (G y))) (DG y) /\
    cancel (DG y) (hom_comp q (D (G y)))) ->
  let g y := f (G y) in
  let E y := hom_comp (D (G y)) (DG y) in
  E 0=k -> has_norm_differential NY N V g 0 (E 0) ->
  has_norm_differential NY OJ V E 0 K -> 0<=C ->
  (forall u v, N (K v u)<=C*(NY u*NY v)) ->
  let M := f @` setT in
  exists b, is_local_second_fundamental_form M 0 b /\
    (forall u v, b (k u) (k v)=K v u) /\
    mk2_second_fundamental_form_norm (Tan M 0) b = mk2_regraph_bilinear_norm K /\
    (mk2_regraph_bilinear_norm K<=C%:E)%E.
Proof.
move=> hf hf0 hG0 hV0 hj hPf hJ hK hAdj hD hInv g E hE0 hE hDiff hC hBound M.
have hM := @mk2_graph_section_submanifold R n m f p j 2%N hj hPf hJ hf.
have hM0 : M 0 by exists (0:Y); last exact hf0.
have hg0 : g 0=0 by rewrite /g hG0 hf0.
have hMap y (_ : V y) : M (g y) by exists (G y).
have hTan y (hy : V y) : Tan M (g y)=range (E y).
  rewrite (@mk2_graph_section_tangent R n m f p (D (G y)) (G y) hPf (hD (G y))).
  apply/seteqP; split=> z.
  - move=> [u _ <-]; exists (q (D (G y) u)); first exact Logic.I.
    by rewrite /E hom_compE -[q (D (G y) u)]hom_compE (hInv y hy).1.
  - move=> [u _ <-]; by exists (DG y u).
have hQ y (hy : V y) : cancel (E y) q.
  move=> u; exact: ((hInv y hy).2 u).
have [b hb] := @allard_2_5_1_local_second_fundamental_form R n m M 0 hM hM0.
have he := @mk2_5_2_tangent_graph_form_at_origin R n m M V g E K k q b
  hM hV0 hg0 hE0 hAdj hMap hTan hQ hE hDiff hb.
exists b; split=> //; split=> //; split.
- have hT : Tan M 0=range k by rewrite -{1}hg0 (hTan 0 hV0) hE0.
  rewrite /mk2_second_fundamental_form_norm /mk2_regraph_bilinear_norm hT.
  congr ereal_sup; apply/seteqP; split=> t.
  + move=> [->|[x [y [[u _ <-] [[v _ <-] [hu [hv ->]]]]]]]; first by left.
    right; exists u,v; by rewrite -!hK -he.
  + move=> [->|[u [v [hu [hv ->]]]]]; first by left.
    right; exists (k u),(k v); split; first by exists u.
    split; first by exists v.
    by rewrite !hK hu hv he.
- apply: ge_ereal_sup=> t [->|[u [v [hu [hv ->]]]]].
  + by rewrite lee_fin.
  + rewrite lee_fin; move: (hBound u v); by rewrite hu hv mul1r mulr1.
Qed.
End RegraphOrigin.
