(** Federer (1969), 4.1.34, p. 394: the scalar
    replacement calculation in the original proof of
    the exterior-derivative formula. Derive each bracket
    term from the preceding scalar/vector differential
    product rule.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom Bilinear RealNormUP NormDifferentialUP NormClassOneUP
  NormRegularity NormRegularityBilinear NormDifferentialScalarProduct NormedPrimitiveCell
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  CurrentMapDifferential CurrentClassOneMapDifferential LieProductActual LieScalarDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section LieProductScalarRules.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Variables alpha beta:X->X.
Hypotheses (hAlpha:norm_class hNX hNX U alpha 1%N)
  (hBeta:norm_class hNX hNX U beta 1%N).
Local Notation bracket:=(@lie_product_vectorfield R n U).

(** Source for [lie_product_vectorfield_antisymmetry]: the
    defining difference changes sign on interchanging fields,
    supporting the scalar cancellation in 4.1.34, p. 394. *)
Lemma lie_product_vectorfield_antisymmetry x:U x->
  bracket beta alpha x= -bracket alpha beta x.
Proof.
move=>hx;rewrite (@lie_product_vectorfield_value R n U beta alpha hBeta hAlpha x hx)
  (@lie_product_vectorfield_value R n U alpha beta hAlpha hBeta x hx).
by rewrite opprB.
Qed.

Variable f:X->R^o.
Hypothesis hf:norm_class hNX (@scalar_absolute_value_norm R) U f 1%N.

(** Source for [lie_product_scalar_right]: replacing beta
    by f beta gives f[alpha,beta]+alpha(f) beta,
    the scalar replacement used in Federer 4.1.34,
    p. 394. Only the original class-one hypotheses occur. *)
Theorem lie_product_scalar_right x:U x->
  bracket alpha (fun y=>f y*:beta y) x=
    f x*:bracket alpha beta x+(@lie_scalar_operator R n U alpha f x)*:beta x.
Proof.
move=>hx.
have hFB:=@norm_class_scalar_product R X X NX NX hNX hNX U f beta 1%N hf hBeta.
pose A:=@current_map_differential R n n U alpha x.
pose B:=@current_map_differential R n n U beta x.
pose df:=@lie_scalar_differential R n U f x.
have hA:=@current_class_one_map_differential R n n U alpha hAlpha x hx.
have hB:=@current_class_one_map_differential R n n U beta hBeta x hx.
have hDf:=@lie_scalar_differential_actual R n U f hf x hx.
have hProduct:=@norm_differential_scalar_product R X X NX NX hNX hNX U f beta x
  df B hDf hB.
rewrite (@lie_product_vectorfield_value R n U alpha (fun y=>f y*:beta y)
    hAlpha hFB x hx)
  (@current_map_differential_unique R n n U (fun y=>f y*:beta y) x _ hProduct)
  (@lie_product_vectorfield_value R n U alpha beta hAlpha hBeta x hx).
change (df (alpha x)*:beta x+f x*:B (alpha x)-A (f x*:beta x)=
  f x*:(B (alpha x)-A (beta x))+df (alpha x)*:beta x).
rewrite (linZ (hom_linear A)) scalerBr.
by rewrite -addrA addrC.
Qed.

End LieProductScalarRules.

Section LieProductScalarLeft.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Variables alpha beta:X->X.
Hypotheses (hAlpha:norm_class hNX hNX U alpha 1%N)
  (hBeta:norm_class hNX hNX U beta 1%N).
Local Notation bracket:=(@lie_product_vectorfield R n U).

Variable f:X->R^o.
Hypothesis hf:norm_class hNX (@scalar_absolute_value_norm R) U f 1%N.

(** Source for [lie_product_scalar_left]: replacing alpha
    by f alpha gives f[alpha,beta]-beta(f) alpha,
    the other scalar term needed by the original
    cancellation argument of 4.1.34, p. 394. *)
Theorem lie_product_scalar_left x:U x->
  bracket (fun y=>f y*:alpha y) beta x=
    f x*:bracket alpha beta x-(@lie_scalar_operator R n U beta f x)*:alpha x.
Proof.
move=>hx.
have hFA:=@norm_class_scalar_product R X X NX NX hNX hNX U f alpha 1%N hf hAlpha.
have hSwap:=@lie_product_vectorfield_antisymmetry R n U beta
  (fun y=>f y*:alpha y) hBeta hFA x hx.
have hRight:=@lie_product_scalar_right R n U beta alpha hBeta hAlpha f hf x hx.
have hOriginal:=@lie_product_vectorfield_antisymmetry R n U alpha beta hAlpha hBeta x hx.
rewrite hRight hOriginal scalerN opprD opprK in hSwap.
exact:hSwap.
Qed.
End LieProductScalarLeft.
