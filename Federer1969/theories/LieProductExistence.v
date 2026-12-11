(** Federer (1969), 4.1.34, p. 394: prove that the
    original Lie-product graph exists, before selecting an
    opaque value. The graph is empty when U is empty.
     *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness NormDifferentialUP NormDifferentialDirectional
  PartialFunctionUP LieProductUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [lie_product_exists]: the formula in
    Federer 4.1.34, p. 394, defines a single-valued
    vector field with precisely the original domain. *)
Theorem lie_product_exists (R:realType) n (U:set (R_n R n))
    (alpha beta:R_n R n->R_n R n):
  exists L,is_lie_product U alpha beta L.
Proof.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose G x v:=U x /\ exists A B:Hom (R_n R n) (R_n R n),
  has_norm_differential NX NX U alpha x A /\
  has_norm_differential NX NX U beta x B /\ v=B (alpha x)-A (beta x).
have hSingle:forall x v w,G x v->G x w->v=w.
  move=>x v w [_ [A [B [hA [hB ->]]]]] [_ [C [D [hC [hD ->]]]]].
  have ->:A=C:=norm_differential_unique hNX hNX hA hC.
  have ->:B=D:=norm_differential_unique hNX hNX hB hD.
  by [].
exists (@Build_partial_function (R_n R n) (R_n R n)
  G hSingle).
by move=>x v.
Qed.
