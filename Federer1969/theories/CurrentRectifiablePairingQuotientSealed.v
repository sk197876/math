(** Federer (1969), 4.1.30, p. 388:
    the independent scalar coarea auxiliary is opaque.
    Its public law retains its exact partial
    graph; neither the pairing construction nor a
    differential choice is part of its interface. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  AlternatingForms PartialFunctionUP ExtendedRealOrderTopology
  CurrentRectifiablePairingQuotientUP CurrentRectifiablePairingQuotientExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module Type CurrentRectifiablePairingQuotientSignature.
(** Source for [value]: the scalar auxiliary in the weighted-area
    proof of 4.1.30, p. 388. *)
Parameter value:forall (R:realType) n nu m,
  (R_n R n->Prop)->(R_n R n->R_n R nu)->
  (R_n R n->exterior_power (R_n R n) m)->
  (R_n R nu->A_m (R_n R nu) R^o m)->
  partial_function (R_n R n) (extended_real_line R).
(** Source for [laws]: its independent exact graph, 4.1.30,
    p. 388, including scalar critical zero. *)
Parameter laws:forall (R:realType) n nu m W G xi k,
  @is_current_rectifiable_pairing_quotient R n nu m W G xi k
    (@value R n nu m W G xi k).
End CurrentRectifiablePairingQuotientSignature.

Module CurrentRectifiablePairingQuotient:CurrentRectifiablePairingQuotientSignature.
(** Source for [value]: select the proved auxiliary only after
    existence for 4.1.30, p. 388. *)
Definition value (R:realType) n nu m W G xi k:=
  projT1 (cid (@current_rectifiable_pairing_quotient_exists R n nu m W G xi k)).
(** Source for [laws]: its exact original auxiliary law,
    4.1.30, p. 388. *)
Lemma laws (R:realType) n nu m W G xi k:
  @is_current_rectifiable_pairing_quotient R n nu m W G xi k
    (@value R n nu m W G xi k).
Proof.
exact:(projT2 (cid (@current_rectifiable_pairing_quotient_exists R n nu m W G xi k))).
Qed.
End CurrentRectifiablePairingQuotient.
