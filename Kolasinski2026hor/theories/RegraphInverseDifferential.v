(** MK2, Remark 5.2. Differentiate the inversion map on the
    Euclidean endomorphism algebra, then apply the chain rule. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness FiniteCoordinates EuclideanHomOperator
  EuclideanEndomorphismAlgebra AlgebraUP AlgebraInverseUP AlgebraInverse
  NormAlgebraInverseDifferential NormDifferentialUP NormDifferentialChain NormDifferentialLocal
  PartialFunctionUP PartialFunctionExtensionSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegraphInverseDifferential.
Variables (R : realType) (m : nat).
Local Notation hP := (@euclidean_inner_productP R m).
Local Notation H := (Hom (R_n R m) (R_n R m)).
Local Notation Y := (R_n R m).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation A := (@euclidean_endomorphism_algebra R m).
Local Notation ON := (@euclidean_operator_norm R m m).
Local Notation hON := (@euclidean_operator_norm_is_norm R m m).
Local Notation GL := (partial_function_domain (algebra_inverse A)).

Definition mk2_regraph_operator_inverse : A -> A :=
  @PartialFunctionExtension.value A A (algebra_inverse A) 0.
Local Notation Phi := mk2_regraph_operator_inverse.

Lemma mk2_regraph_operator_inverse_value (L M : H) :
  cancel L M -> cancel M L -> GL L /\ Phi L = M.
Proof.
move=> hLM hML.
have hI : is_two_sided_algebra_inverse (A:=A) L M.
  split.
  - change (hom_comp L M = hom_of_linear (linear_id Y)).
    by apply: hom_ext=> u; rewrite hom_compE hom_of_linearE hML.
  - change (hom_comp M L = hom_of_linear (linear_id Y)).
    by apply: hom_ext=> u; rewrite hom_compE hom_of_linearE hLM.
have hm := (@algebra_inverse_graph R A L M).2 hI.
split.
- exact: ex_intro _ M hm.
- exact: (@PartialFunctionExtension.laws A A (algebra_inverse A) 0 L M hm).
Qed.

Theorem mk2_5_2_inversion_differential (T : H) :
  GL T -> exists D : Hom H H, has_norm_differential ON ON GL Phi T D /\
    forall S u, D S u = -Phi T (S (Phi T u)).
Proof.
move=> hT.
have hPhi L (hL : GL L) : is_two_sided_algebra_inverse (A:=A) L (Phi L).
  have [M hM] := hL.
  rewrite /mk2_regraph_operator_inverse (@PartialFunctionExtension.laws A A (algebra_inverse A) 0 L M hM).
  exact: (@algebra_inverse_graph R A L M).1 hM.
pose D := algebra_inverse_linear_term (Phi T).
exists D; split.
- exact (@norm_algebra_inverse_differential R A ON hON
    (@euclidean_endomorphism_norm_product R m) (@euclidean_endomorphism_algebra_complete R m)
    Phi hPhi T hT).
- move=> S u.
  change ((-hom_comp (Phi T) (hom_comp S (Phi T))) u = -Phi T (S (Phi T u))).
  by rewrite -[(-hom_comp _ _)]scaleN1r hom_scaleE !hom_compE scaleN1r.
Qed.

Lemma mk2_5_2_inverse_second_differential (U V : set Y) (G : Y -> Y)
    (DF DG : Y -> H) (y : Y) (B : Hom Y H) :
  V y -> (forall z, V z -> U (G z)) ->
  (forall z, V z -> cancel (DF (G z)) (DG z) /\ cancel (DG z) (DF (G z))) ->
  has_norm_differential N N V G y (DG y) ->
  has_norm_differential N ON U DF (G y) B ->
  exists D : Hom Y H, has_norm_differential N ON V DG y D /\
    forall u v, D v u = -DG y (B (DG y v) (DG y u)).
Proof.
move=> hy hG hInv hdG hDF.
have hBoth z (hz : V z) : GL (DF (G z)) /\ Phi (DF (G z)) = DG z :=
  mk2_regraph_operator_inverse_value (hInv z hz).1 (hInv z hz).2.
have [L [hL hValue]] := mk2_5_2_inversion_differential (hBoth y hy).1.
have hh := norm_differential_chain NX NX hON hdG hDF.
have hFirst := norm_differential_restrict (fun z hz=>conj hz (hG z hz))
  (norm_differential_interior hdG) hh.
have hComp := norm_differential_chain NX hON hON hFirst hL.
have hSecond := norm_differential_restrict (fun z hz=>conj hz (hBoth z hz).1)
  (norm_differential_interior hdG) hComp.
exists (hom_comp L (hom_comp B (DG y))); split.
- apply: (norm_differential_domain_agreement NX _ hSecond).
  exact: (fun z hz=>(hBoth z hz).2).
- move=> u v; by rewrite !hom_compE hValue (hBoth y hy).2.
Qed.
End RegraphInverseDifferential.
