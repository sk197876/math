(** Federer (1969), 4.1.34, p. 394: opaque original
    Lie product. The public operation exposes only its
    independent exact graph; the proved witness stays
    hidden by module ascription.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import GrassmannAbbreviations PartialFunctionUP
  LieProductUP LieProductExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module Type LieProductSignature.
(** Source for [value]: the original Lie-product field,
    Federer 4.1.34, p. 394. *)
Parameter value:forall (R:realType) n (U:set (R_n R n)),
  (R_n R n->R_n R n)->(R_n R n->R_n R n)->
    partial_function (R_n R n) (R_n R n).
(** Source for [laws]: the original exact graph on U,
    Federer 4.1.34, p. 394. *)
Parameter laws:forall (R:realType) n (U:set (R_n R n))
    (alpha beta:R_n R n->R_n R n),
  is_lie_product U alpha beta (@value R n U alpha beta).
End LieProductSignature.
Module LieProduct:LieProductSignature.
(** Source for [value]: choose the separately proved
    Lie-product graph, supporting 4.1.34, p. 394. *)
Definition value (R:realType) n (U:set (R_n R n))
    (alpha beta:R_n R n->R_n R n):=
  projT1 (cid (@lie_product_exists R n U alpha beta)).
(** Source for [laws]: the chosen graph has the
    original defining relation, supporting 4.1.34, p. 394. *)
Lemma laws (R:realType) n (U:set (R_n R n))
    (alpha beta:R_n R n->R_n R n):
  is_lie_product U alpha beta (@value R n U alpha beta).
Proof. exact:projT2 (cid (@lie_product_exists R n U alpha beta)). Qed.
End LieProduct.
