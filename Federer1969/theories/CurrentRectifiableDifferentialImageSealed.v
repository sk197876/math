(** Federer (1969), 4.1.30, pp. 387–388:
    seal the actual unnormalised approximate
    exterior image used in the action integral.
    Its public graph retains critical and
    exceptional-point domains exactly. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading PartialFunctionUP CurrentRectifiableDifferentialImageUP
  CurrentRectifiableDifferentialImageExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module Type CurrentRectifiableDifferentialImageSignature.
(** Source for [value]: Lambda_m ap Dg xi in the action integral,
    4.1.30, pp. 387–388. *)
Parameter value:forall (R:realType) n nu m,
  set (R_n R n)->(R_n R n->R_n R nu)->
  (R_n R n->exterior_power (R_n R n) m)->
  partial_function (R_n R n) (exterior_power (R_n R nu) m).
(** Source for [laws]: its exact original partial graph,
    4.1.30, pp. 387–388. *)
Parameter laws:forall (R:realType) n nu m
  (W:set (R_n R n)) (G:R_n R n->R_n R nu)
  (xi:R_n R n->exterior_power (R_n R n) m),
  @is_current_rectifiable_differential_image R n nu m W G xi
    (@value R n nu m W G xi).
End CurrentRectifiableDifferentialImageSignature.

Module CurrentRectifiableDifferentialImage:CurrentRectifiableDifferentialImageSignature.
(** Source for [value]: existence of the original coefficient,
    4.1.30, pp. 387–388; the witness is hidden. *)
Definition value (R:realType) n nu m (W:set (R_n R n))
    (G:R_n R n->R_n R nu) (xi:R_n R n->exterior_power (R_n R n) m):=
  projT1 (cid (@current_rectifiable_differential_image_exists R n nu m W G xi)).
(** Source for [laws]: its original action-coefficient graph,
    4.1.30, pp. 387–388. *)
Lemma laws (R:realType) n nu m (W:set (R_n R n))
    (G:R_n R n->R_n R nu) (xi:R_n R n->exterior_power (R_n R n) m):
  @is_current_rectifiable_differential_image R n nu m W G xi
    (@value R n nu m W G xi).
Proof. exact:(projT2 (cid (@current_rectifiable_differential_image_exists R n nu m W G xi))). Qed.
End CurrentRectifiableDifferentialImage.
