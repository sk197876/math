(** MK2, Remark 5.2. The second derivative of the reparametrised
    graph comes from the differentiated inverse and product rules. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP FiniteCoordinates EuclideanHomOperator
  OrthogonalInjectionSpaces HomSpaceTopology NormDifferentialUP NormDifferentialChain
  NormDifferentialLinear ProductInnerDifferential NormDifferentialLocal NormDifferentialBilinearProduct
  NormBilinearDifferentialAlgebra.
From MK2 Require Import RegraphInverseDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegraphSecondDerivative.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation H := (Hom Y Y).
Local Notation J := (Hom Y X).
Local Notation NY := (inner_norm hB).
Local Notation hNY := (inner_norm_real_norm hB).
Local Notation OH := (@euclidean_operator_norm R m m).
Local Notation hOH := (@euclidean_operator_norm_is_norm R m m).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation hOJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation OQ := (@euclidean_operator_norm R n m).
Local Notation bP := (@coordinate_basisP R n).
Local Notation bB := (@coordinate_basisP R m).

Lemma mk2_5_2_regraph_second_differential (U V : set Y) (G : Y -> Y)
    (Df : Y -> J) (DG : Y -> H) (q : Hom X Y) (y : Y) (K : Hom Y J) :
  V y -> (forall z, V z -> U (G z)) ->
  (forall z, V z ->
    cancel (hom_comp q (Df (G z))) (DG z) /\ cancel (DG z) (hom_comp q (Df (G z)))) ->
  has_norm_differential NY NY V G y (DG y) ->
  has_norm_differential NY OJ U Df (G y) K ->
  exists L : Hom Y J,
    has_norm_differential NY OJ V (fun z=>hom_comp (Df (G z)) (DG z)) y L /\
    forall u v,
    let a := DG y u in let b := DG y v in
    L v u = K b a - Df (G y) (DG y (q (K b a))).
Proof.
move=> hy hG hInv hdG hK.
pose Q := @HomMap R J H (fun L=>hom_comp q L)
  (introT (asboolP _) (@hom_postcompose_linear R Y X Y q)).
have hQ : norm_bounded_linear OJ OH Q.
  exists (OQ q); split; first exact: hom_operator_norm_nonnegative.
  move=> L; change (OH (hom_comp q L)<=OQ q*OJ L).
  exact (@hom_operator_norm_comp_general R Y X Y _ _ _ hB hP hB m _ n _ bB bP q L).
have hDF := @norm_differential_postcompose_linear R Y J H NY OJ OH
  hNY hOJ hOH U Df (G y) K Q hQ hK.
have [B [hB' hBval]] := @mk2_5_2_inverse_second_differential R m U V
  G (fun x=>hom_comp q (Df x)) DG y (hom_comp Q K)
  hy hG hInv hdG hDF.
have hOuter := norm_differential_chain hNY hNY hOJ hdG hK.
have hF := norm_differential_restrict (fun z hz=>conj hz (hG z hz))
  (norm_differential_interior hdG) hOuter.
pose Bcomp := @hom_comp R Y Y X.
have hBC : bilinear Bcomp := conj (@hom_precompose_linear R Y Y X) (@hom_postcompose_linear R Y Y X).
have hBN L M : OJ (Bcomp L M)<=1*(OJ L*OH M).
  rewrite mul1r.
  exact (@hom_operator_norm_comp_general R Y Y X _ _ _ hB hB hP m _ m _ bB bB L M).
pose M := hom_comp K (DG y).
pose L := norm_bilinear_product_linear_term hBC (Df (G y)) (DG y) M B.
exists L; split.
- exact (@norm_differential_bilinear_product R Y J H J NY OJ OH OJ hNY hOJ hOH hOJ
    Bcomp hBC 1 V (fun z=>Df (G z)) DG y M B ler01 hBN hF hB').
- move=> u v a b.
  change ((Bcomp (M v) (DG y) + Bcomp (Df (G y)) (B v)) u =
    K b a-Df (G y) (DG y (q (K b a)))).
  rewrite hom_addE /Bcomp /M !hom_compE hBval.
  change (K b a+Df (G y) (-DG y (q (K b a))) =
    K b a-Df (G y) (DG y (q (K b a)))).
  by rewrite -[(-DG y _)]scaleN1r (linZ (hom_linear (Df (G y)))) scaleN1r.
Qed.
End RegraphSecondDerivative.
