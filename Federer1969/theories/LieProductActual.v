(** Federer (1969), 4.1.34, p. 394: the opaque
    Lie graph has precisely the original open domain
    for class-one fields, and its values use their
    actual first differentials.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness NormClassOneUP NormRegularity NormDifferentialUP
  CurrentMapDifferential CurrentClassOneMapDifferential
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionality
  PartialFunctionExtensionSealed LieProductUP LieProductSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LieProductActual.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Variables alpha beta:X->X.
Local Notation L:=(@LieProduct.value R n U alpha beta).

(** Source for [lie_product_actual_graph]: any two actual
    differentials give the original Lie value, Federer
    4.1.34, p. 394. No unrelated derivative field is used. *)
Lemma lie_product_actual_graph x (A B:Hom X X):
  U x->has_norm_differential NX NX U alpha x A->
  has_norm_differential NX NX U beta x B->
  partial_function_graph L x (B (alpha x)-A (beta x)).
Proof.
move=>hx hA hB;apply:(@LieProduct.laws R n U alpha beta x _).2.
split;first exact:hx.
exists A,B;by split=>//;split.
Qed.

(** Source for [lie_product_class_one_domain]: class-one
    alpha,beta have a Lie value at every original x in U,
    Federer 4.1.34, p. 394. The graph introduces no
    values outside U, including when U is empty. *)
Theorem lie_product_class_one_domain:
  norm_class hNX hNX U alpha 1%N->norm_class hNX hNX U beta 1%N->
  partial_function_domain L=U.
Proof.
move=>hAlpha hBeta;apply/seteqP;split.
- move=>x [v hv];exact:((@LieProduct.laws R n U alpha beta x v).1 hv).1.
- move=>x hx.
  pose A:=@current_map_differential R n n U alpha x.
  pose B:=@current_map_differential R n n U beta x.
  exists (B (alpha x)-A (beta x)); apply (@lie_product_actual_graph x A B hx).
  * exact:(@current_class_one_map_differential R n n U alpha hAlpha x hx).
  * exact:(@current_class_one_map_differential R n n U beta hBeta x hx).
Qed.

(** Source for [lie_product_vectorfield]: a total auxiliary
    representative of the original partial Lie field, used
    only on U in the formulas of Federer 4.1.34,
    p. 394. The public graph remains exact. *)
Definition lie_product_vectorfield:X->X:=
  @PartialFunctionExtension.value X X L 0.

(** Source for [lie_product_vectorfield_value]: the original
    formula [alpha,beta](x)=D beta(x)alpha(x)-D alpha(x)beta(x),
    Federer 4.1.34, p. 394, at every point of U. *)
Theorem lie_product_vectorfield_value:
  norm_class hNX hNX U alpha 1%N->norm_class hNX hNX U beta 1%N->
  forall x,U x->lie_product_vectorfield x=
    (@current_map_differential R n n U beta x) (alpha x)-
    (@current_map_differential R n n U alpha x) (beta x).
Proof.
move=>hAlpha hBeta x hx.
apply:(@PartialFunctionExtension.laws X X L 0 x _).
apply (@lie_product_actual_graph x (@current_map_differential R n n U alpha x)
  (@current_map_differential R n n U beta x) hx).
- exact:(@current_class_one_map_differential R n n U alpha hAlpha x hx).
- exact:(@current_class_one_map_differential R n n U beta hBeta x hx).
Qed.
End LieProductActual.

(** Source for [lie_product_graph_antisymmetry]: interchanging
    the fields negates their Lie product, directly from
    the printed defining difference in 4.1.34, p. 394.
    The two exact partial domains agree. *)
Theorem lie_product_graph_antisymmetry (R:realType) n (U:set (R_n R n))
    (alpha beta:R_n R n->R_n R n) x v:
  partial_function_graph (@LieProduct.value R n U alpha beta) x v <->
  partial_function_graph (@LieProduct.value R n U beta alpha) x (-v).
Proof.
rewrite (@LieProduct.laws R n U alpha beta x v)
  (@LieProduct.laws R n U beta alpha x (-v)).
split.
- move=>[hx [A [B [hA [hB hValue]]]]];split;first exact:hx.
  exists B,A;split;first exact:hB.
  split;first exact:hA.
  by rewrite hValue opprB.
- move=>[hx [A [B [hA [hB hValue]]]]];split;first exact:hx.
  exists B,A;split;first exact:hB.
  split;first exact:hA.
  have h:=congr1 -%R hValue.
  change (-(-v) = -(B (beta x)-A (alpha x))) in h.
  by rewrite opprK opprB in h.
Qed.

(** Source for [lie_product_empty_domain]: empty U gives
    the actual empty partial graph, preserving the open-set
    endpoint of Federer 4.1.34, p. 394. *)
Theorem lie_product_empty_domain (R:realType) n
    (alpha beta:R_n R n->R_n R n):
  @LieProduct.value R n set0 alpha beta=@partial_function_empty (R_n R n) (R_n R n).
Proof.
apply:partial_function_graph_extensionality=>x v.
rewrite (@LieProduct.laws R n set0 alpha beta x v).
by split=>[[]|[]].
Qed.
