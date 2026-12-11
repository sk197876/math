(** Federer (1969), 4.1.28, p. 385, proof
    of (3) to (2): trimming the source by
    the inverse image of a target set multiplies
    the actual area density by its characteristic.
    Use the original partial differential and the
    original nonzero-Jacobian domain of 4.1.25, p. 383. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorMaps PartialFunctionUP PartialFunctionExtensionUP
  CharacteristicFunctionUP CharacteristicFunctionSealed
  CurrentAreaNormalisedImageUP CurrentAreaNormalisedImageSealed
  CurrentAreaFibreDensitySealed CurrentAreaFibreAgreement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalisedCharacteristic.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables m n : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation V := (exterior_power Y m).
Variable f : X -> Y.
Variable xi : X -> exterior_power X m.
Variable B : set Y.
Local Notation chi := (@CharacteristicFunction.value R Y B).
Local Notation hChi := (@CharacteristicFunction.laws R Y B).
Local Notation clipped := (fun x => chi (f x)*:xi x).
Local Notation u := (@CurrentAreaNormalisedImage.value R m n f xi).
Local Notation v := (@CurrentAreaNormalisedImage.value R m n f clipped).
Local Notation eta := (@CurrentAreaFibreDensity.value R h2 X n m f u).
Local Notation zeta := (@CurrentAreaFibreDensity.value R h2 X n m f v).

(** Source for [current_area_normalised_characteristic_inside]:
    on a fibre over B, the trimmed summands
    have precisely the original graph, supporting
    4.1.28, p. 385. No differentiability or
    noncriticality premise is added to the equivalence. *)
Theorem current_area_normalised_characteristic_inside x a :
  B (f x) ->
  (partial_function_graph u x a <-> partial_function_graph v x a).
Proof.
move=> hB.
have hPoint : clipped x=xi x.
  by rewrite (characteristic_on_set hChi hB) scale1r.
rewrite (@CurrentAreaNormalisedImage.laws R m n f xi x a)
  (@CurrentAreaNormalisedImage.laws R m n f clipped x a).
split.
- move=> [D [hD [hJ hValue]]]; exists D; split; first exact: hD.
  split; first exact: hJ.
  by rewrite /current_area_normalised_image_coefficient hPoint.
- move=> [D [hD [hJ hValue]]]; exists D; split; first exact: hD.
  split; first exact: hJ.
  by rewrite /current_area_normalised_image_coefficient hPoint in hValue.
Qed.

(** Source for [current_area_normalised_characteristic_outside]:
    every defined trimmed summand is zero off B,
    while its original partial domain is retained,
    supporting the full-fibre argument of 4.1.28,
    p. 385. No value is assigned at a
    critical or nondifferentiable source point. *)
Theorem current_area_normalised_characteristic_outside x a :
  ~B (f x) -> partial_function_graph v x a -> a=0.
Proof.
move=> hB hGraph.
have [D [hD [hJ hValue]]] :=
  (@CurrentAreaNormalisedImage.laws R m n f clipped x a).1 hGraph.
have hPoint : clipped x=0.
  by rewrite (characteristic_off_set hChi hB) scale0r.
have hZero : current_area_normalised_image_coefficient clipped x D=0.
  by rewrite /current_area_normalised_image_coefficient hPoint linear0 scaler0.
exact: (eq_trans (esym hValue) hZero).
Qed.

(** Source for [current_area_characteristic_density_extension]:
    any original total representative of the area
    density yields the characteristic-multiplied representative
    of the trimmed source image, as needed for
    4.1.28(3) to (2), p. 385. Extra off-B
    points in the trimmed domain cause no loss
    of any original source value. *)
Theorem current_area_characteristic_density_extension (w : Y -> V) :
  is_partial_function_total_extension eta w ->
  is_partial_function_total_extension zeta (fun y => chi y*:w y).
Proof.
move=> hW.
exact: (@current_area_characteristic_fibre_extension R h2 X n m f u v eta zeta B w
  (@CurrentAreaFibreDensity.laws R h2 X n m f u)
  (@CurrentAreaFibreDensity.laws R h2 X n m f v) hW
  current_area_normalised_characteristic_inside
  current_area_normalised_characteristic_outside).
Qed.
End NormalisedCharacteristic.
