(** Federer (1969), 4.1.34, p. 394: independent exact
    graph of the Lie product on the original open domain.
    The differential is the earlier sealed partial
    differential, used only at domain points. Existence
    and the opaque value are separate.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness NormDifferentialUP
  PartialFunctionUP PartialFunctionExtensionality.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [is_lie_product]: the original formula
    [alpha,beta]=D beta(alpha)-D alpha(beta), Federer
    4.1.34, p. 394. The graph uses actual differentials
    of both fields. Class one gives exactly domain U. *)
Definition is_lie_product (R:realType) n (U:set (R_n R n))
    (alpha beta:R_n R n->R_n R n)
    (L:partial_function (R_n R n) (R_n R n)):Prop:=
  forall x v,partial_function_graph L x v <->
    U x /\ exists A B:Hom (R_n R n) (R_n R n),
      has_norm_differential (inner_norm (@euclidean_inner_productP R n))
        (inner_norm (@euclidean_inner_productP R n)) U alpha x A /\
      has_norm_differential (inner_norm (@euclidean_inner_productP R n))
        (inner_norm (@euclidean_inner_productP R n)) U beta x B /\
      v=B (alpha x)-A (beta x).

(** Source for [lie_product_unique]: the displayed
    formula determines the original vector field on U,
    supporting Federer 4.1.34, p. 394. *)
Lemma lie_product_unique (R:realType) n (U:set (R_n R n))
    (alpha beta:R_n R n->R_n R n)
    (L M:partial_function (R_n R n) (R_n R n)):
  is_lie_product U alpha beta L->is_lie_product U alpha beta M->L=M.
Proof.
move=>hL hM;apply:partial_function_graph_extensionality=>x v.
by rewrite (hL x v) (hM x v).
Qed.
