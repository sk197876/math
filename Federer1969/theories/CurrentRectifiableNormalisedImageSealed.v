(** Federer (1969), 4.1.30, p. 388:
    the normalized intrinsic summand is opaque.
    Its actual partial graph exposes no ambient
    representative, default differential or construction witness. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading PartialFunctionUP CurrentRectifiableNormalisedImageUP
  CurrentRectifiableNormalisedImageExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module Type CurrentRectifiableNormalisedImageSignature.
(** Source for [value]: the summand Lambda_m ap Dg xi/ap J_m g
    in 4.1.30, p. 388, with its original partial domain. *)
Parameter value:forall (R:realType) n nu m,
  set (R_n R n)->(R_n R n->R_n R nu)->
  (R_n R n->exterior_power (R_n R n) m)->
  partial_function (R_n R n) (exterior_power (R_n R nu) m).
(** Source for [laws]: the exact original graph, 4.1.30, p. 388. *)
Parameter laws:forall (R:realType) n nu m
  (W:set (R_n R n)) (G:R_n R n->R_n R nu)
  (xi:R_n R n->exterior_power (R_n R n) m),
  @is_current_rectifiable_normalised_image R n nu m W G xi
    (@value R n nu m W G xi).
End CurrentRectifiableNormalisedImageSignature.

Module CurrentRectifiableNormalisedImage:CurrentRectifiableNormalisedImageSignature.
(** Source for [value]: the proved original partial coefficient,
    supporting 4.1.30, p. 388. *)
Definition value (R:realType) n nu m (W:set (R_n R n))
    (G:R_n R n->R_n R nu) (xi:R_n R n->exterior_power (R_n R n) m):=
  projT1 (cid (@current_rectifiable_normalised_image_exists R n nu m W G xi)).
(** Source for [laws]: its intrinsic approximate-differential graph,
    4.1.30, p. 388. *)
Lemma laws (R:realType) n nu m (W:set (R_n R n))
    (G:R_n R n->R_n R nu) (xi:R_n R n->exterior_power (R_n R n) m):
  @is_current_rectifiable_normalised_image R n nu m W G xi
    (@value R n nu m W G xi).
Proof. exact:(projT2 (cid (@current_rectifiable_normalised_image_exists R n nu m W G xi))). Qed.
End CurrentRectifiableNormalisedImage.
