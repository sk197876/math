(** Federer (1969), 4.1.34, p. 394: the actual
    C2 product-rule display and scalar differential-operator
    commutator. The second-differential graph and its symmetry
    come from 3.1.11, rather than an assumed Hessian field.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals ring.
From Federer Require Import Hom Bilinear RealNormUP NormDifferentialUP NormClassOneUP NormRegularity
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  ContinuousMultilinearNorm NormHigherDifferentialUP MultilinearSuccessorArguments
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  CurrentMapDifferential CurrentClassOneMapDifferential LieProductActual
  LieScalarDifferential LieSecondScalarDifferential LieScalarDirectionalProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section LieScalarCommutator.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation abs:=(fun t:R^o=>`|t|).
Local Notation hAbs:=(@scalar_absolute_value_norm R).
Local Notation Z:=(fun k=>@ContinuousMultilinear.space R k X R^o NX abs hNX hAbs).
Local Notation ev:=(fun k=>@ContinuousMultilinear.evaluation R k X R^o NX abs hNX hAbs).
Local Notation ZN:=(fun k=>@ContinuousMultilinear.norm R k X R^o NX abs hNX hAbs).
Local Notation hZ:=(fun k=>@ContinuousMultilinear.laws R k X R^o NX abs hNX hAbs).
Local Notation op:=(@continuous_multilinear_one_operator R X R^o (Z 1%N)
  NX abs (ev 1%N) (ZN 1%N) (hZ 1%N)).
Variable U:set X.
Variables alpha beta:X->X.
Hypothesis hAlpha:norm_class hNX hNX U alpha 1%N.
Hypothesis hBeta:norm_class hNX hNX U beta 1%N.
Variable g:X->R^o.
Hypothesis hg:norm_class hNX hAbs U g 2%N.
Local Notation Dg:=(@lie_scalar_differential R n U g).
Local Notation A:=(@current_map_differential R n n U alpha).
Local Notation B:=(@current_map_differential R n n U beta).
Local Notation O:=(@lie_scalar_operator R n U).

(** Source for [lie_scalar_directional_product]: the first
    display after the Lie definition in Federer 4.1.34,
    p. 394. The second term is the literal actual
    D2g value on alpha,beta, with its original graph.
    The map and domain are unchanged. *)
Theorem lie_scalar_directional_product x:U x->
  exists z:Z 2%N,
    has_norm_higher_differential NX ev ZN U g 2%N x z /\
    O alpha (O beta g) x=
      Dg x (B x (alpha x))+
      ev 2%N (multilinear_successor_arguments [ffun _:'I_1=>beta x] (alpha x)) z.
Proof.
move=>hx.
have[F [M [z [hF [hM [hSecond [hLink hSym]]]]]]]:=
  @lie_second_scalar_differential_model R n U g hg x hx.
have hB:=@current_class_one_map_differential R n n U beta hBeta x hx.
have hProduct:=@lie_scalar_directional_product_model R n U g F hF x M hM
  beta (B x) hx hB (alpha x).
exists z;split;first exact:hSecond.
change (O alpha (O beta g) x=Dg x (B x (alpha x))+op (M (alpha x)) (beta x))
  in hProduct.
by rewrite hProduct hLink.
Qed.

(** Source for [lie_scalar_commutator]: the second display
    in Federer 4.1.34, p. 394:
    alpha(beta(g))-beta(alpha(g))=[alpha,beta](g).
    It holds for every original C2 scalar g and every
    point of U, including empty U and R^0. *)
Theorem lie_scalar_commutator x:U x->
  O alpha (O beta g) x-O beta (O alpha g) x=
    O (@lie_product_vectorfield R n U alpha beta) g x.
Proof.
move=>hx.
have[F [M [z [hF [hM [hSecond [hLink hSym]]]]]]]:=
  @lie_second_scalar_differential_model R n U g hg x hx.
have hA:=@current_class_one_map_differential R n n U alpha hAlpha x hx.
have hB:=@current_class_one_map_differential R n n U beta hBeta x hx.
have hProductBeta:=@lie_scalar_directional_product_model R n U g F hF x M hM
  beta (B x) hx hB (alpha x).
have hProductAlpha:=@lie_scalar_directional_product_model R n U g F hF x M hM
  alpha (A x) hx hA (beta x).
change (O alpha (O beta g) x=Dg x (B x (alpha x))+
  op (M (alpha x)) (beta x)) in hProductBeta.
change (O beta (O alpha g) x=Dg x (A x (beta x))+
  op (M (beta x)) (alpha x)) in hProductAlpha.
rewrite hProductBeta hProductAlpha.
change (Dg x (B x (alpha x))+op (M (alpha x)) (beta x)-
    (Dg x (A x (beta x))+op (M (beta x)) (alpha x))=
  Dg x (@lie_product_vectorfield R n U alpha beta x)).
rewrite (hSym (beta x) (alpha x))
  (@lie_product_vectorfield_value R n U alpha beta hAlpha hBeta x hx) (linB (hom_linear (Dg x))).
ring.
Qed.
End LieScalarCommutator.
