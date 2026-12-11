(** Federer (1969), 4.1.34, p. 394: differentiate
    <alpha,Dg> by the existing bounded bilinear product
    rule. The first-differential model is required to
    represent the original g throughout U, and its
    derivative is actual at x. All such data are
    supplied by class two in the final theorem.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormDifferentialUP
  NormDifferentialLocal NormDifferentialBilinearProduct NormBilinearDifferentialAlgebra
  NormFirstEvaluationBilinear NormBoundedBilinearUP
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  ContinuousMultilinearNorm GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness LieScalarDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section LieScalarDirectionalProduct.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation abs:=(fun t:R^o=>`|t|).
Local Notation hAbs:=(@scalar_absolute_value_norm R).
Local Notation Z:=(@ContinuousMultilinear.space R 1%N X R^o NX abs hNX hAbs).
Local Notation ev:=(@ContinuousMultilinear.evaluation R 1%N X R^o NX abs hNX hAbs).
Local Notation ZN:=(@ContinuousMultilinear.norm R 1%N X R^o NX abs hNX hAbs).
Local Notation hZ:=(@ContinuousMultilinear.laws R 1%N X R^o NX abs hNX hAbs).
Local Notation op:=(@continuous_multilinear_one_operator R X R^o Z NX abs ev ZN hZ).
Variable U:set X.
Variable g:X->R^o.
Variable F:X->Z.
Hypothesis hF:forall y,U y->has_norm_differential NX abs U g y (op (F y)).
Variable x:X.
Variable M:Hom X Z.
Hypothesis hM:has_norm_differential NX ZN U F x M.

(** Source for [lie_scalar_directional_product_model]: the
    product-rule display in Federer 4.1.34, p. 394.
    At direction v the two terms are Dg(D alpha(v))
    and D(Dg)(v)(alpha). The final C2 theorem identifies
    the latter with the actual symmetric D2g value. *)
Theorem lie_scalar_directional_product_model (alpha:X->X) (A:Hom X X):
  U x->has_norm_differential NX NX U alpha x A->forall v,
  @lie_scalar_differential R n U (@lie_scalar_operator R n U alpha g) x v=
    @lie_scalar_differential R n U g x (A v)+op (M v) (alpha x).
Proof.
move=>hx hA v.
have hEV:=@norm_first_evaluation_bounded_bilinear R X R^o Z NX abs ev ZN hZ.
have [C [hC hBound]]:=hEV.2.
have hProduct:=@norm_differential_bilinear_product R X Z X R^o
  NX ZN NX abs hNX (continuous_multilinear_norm_is_norm hAbs hZ) hNX hAbs
  (fun z y=>op z y) hEV.1 C U F alpha x M A hC hBound hM hA.
have hAgreement:forall y,U y->op (F y) (alpha y)=
    @lie_scalar_operator R n U alpha g y.
  move=>y hy;rewrite /lie_scalar_operator (@lie_scalar_differential_unique R n U g y
    (op (F y)) (@hF y hy));by [].
have hActual:=@norm_differential_domain_agreement R X R^o NX abs hNX U
  (fun y=>op (F y) (alpha y)) (@lie_scalar_operator R n U alpha g) x _
  hAgreement hProduct.
rewrite (@lie_scalar_differential_unique R n U (@lie_scalar_operator R n U alpha g)
  x _ hActual).
change (op (M v) (alpha x)+op (F x) (A v)=
  @lie_scalar_differential R n U g x (A v)+op (M v) (alpha x)).
rewrite (@lie_scalar_differential_unique R n U g x (op (F x)) (@hF x hx)).
exact:addrC.
Qed.
End LieScalarDirectionalProduct.
