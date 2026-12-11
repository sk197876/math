(** Federer (1969), 4.1.30, p. 388:
    seal the original partial exterior map after
    proving existence from its independent least-relation laws.
    No ambient representative or generated-span witness is public. *)
From mathcomp Require Import all_boot all_order all_algebra boolp.
From Federer Require Import Hom PartialFunctionUP ExteriorGrading
  PartialExteriorMapUP PartialExteriorMapExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module Type PartialExteriorMapSignature.
(** Source for [value]: Lambda_m ap Dg on the original tangent
    domain, 4.1.30, p. 388. A proof of
    linear representability supplies existence without selecting its model. *)
Parameter value:forall (K:fieldType) (V W:lmodType K) m
  (d:partial_function V W),has_partial_linear_representative d->
  partial_function (exterior_power V m) (exterior_power W m).
(** Source for [laws]: the independently specified exterior laws,
    1.3.1, p. 13, used in 4.1.30, p. 388. *)
Parameter laws:forall (K:fieldType) (V W:lmodType K) m
  (d:partial_function V W) (hD:has_partial_linear_representative d),
  @is_partial_exterior_map K V W m d (@value K V W m d hD).
End PartialExteriorMapSignature.

Module PartialExteriorMaps:PartialExteriorMapSignature.
(** Source for [value]: existence of the original induced partial map,
    supporting 4.1.30, p. 388. The witness is hidden. *)
Definition value (K:fieldType) (V W:lmodType K) m
    (d:partial_function V W) (hD:has_partial_linear_representative d):=
  projT1 (cid (@partial_exterior_map_exists K V W m d hD)).
(** Source for [laws]: its original exterior laws, 4.1.30, p. 388. *)
Lemma laws (K:fieldType) (V W:lmodType K) m
    (d:partial_function V W) (hD:has_partial_linear_representative d):
  @is_partial_exterior_map K V W m d (@value K V W m d hD).
Proof. exact:(projT2 (cid (@partial_exterior_map_exists K V W m d hD))). Qed.
End PartialExteriorMaps.
