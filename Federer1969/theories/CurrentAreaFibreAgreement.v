(** Federer (1969), 4.1.28, p. 385, proof
    of (3) to (2): characteristic trimming on the
    original source respects the actual full-fibre sums
    of 4.1.25, p. 383. Agreement is required
    on every original fibre point, including the
    original partial summand domains. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentCoefficientNorms
  PartialFunctionUP PartialFunctionPostcomposition PartialFunctionExtensionUP
  PartialFibreNumericalSum CurrentAreaFibreSumUP CurrentAreaFibreSumZero
  CurrentAreaFibreDensityUP CharacteristicFunctionUP CharacteristicFunctionSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FibreAgreement.
Variable R : realType.
Variable X : choiceType.
Variables n m : nat.
Local Notation Y := (R_n R n).
Local Notation V := (exterior_power Y m).
Variable f : X -> Y.
Variables u v : partial_function X V.

(** Source for [current_area_fibre_sum_agreement]:
    identical original partial summands on one full
    fibre give the same scalar-pairing sum, as
    used for characteristic trimming in 4.1.28,
    p. 385. Undefined source values remain undefined. *)
Theorem current_area_fibre_sum_agreement y eta :
  (forall x a, f x=y ->
    (partial_function_graph u x a <-> partial_function_graph v x a)) ->
  @is_current_area_fibre_sum R X n m f u y eta ->
  @is_current_area_fibre_sum R X n m f v y eta.
Proof.
move=> hAgreement hSum theta.
have [w [hW hNumerical]] := (@partial_fibre_numerical_sum_graph R X Y f
  (@current_area_fibre_pairing_integrand R X n m u theta) y
  (pairing eta theta)%:E).1 (hSum theta).
apply: (@partial_fibre_numerical_sum_graph R X Y f
  (@current_area_fibre_pairing_integrand R X n m v theta) y
  (pairing eta theta)%:E).2.
exists w; split; last exact: hNumerical.
move=> x hXY.
have [a [hA hPairing]] := @hW x hXY.
exists a; split; last exact: hPairing.
exact: (@hAgreement x a hXY).1 hA.
Qed.
End FibreAgreement.

(** Source for [current_area_fibre_sum_agreement_iff]:
    the symmetric original-domain form of the preceding
    fibre comparison, supporting 4.1.28, p. 385. *)
Theorem current_area_fibre_sum_agreement_iff (R : realType) (X : choiceType) n m
    (f : X -> R_n R n)
    (u v : partial_function X (exterior_power (R_n R n) m)) y eta :
  (forall x a, f x=y ->
    (partial_function_graph u x a <-> partial_function_graph v x a)) ->
  (@is_current_area_fibre_sum R X n m f u y eta <->
    @is_current_area_fibre_sum R X n m f v y eta).
Proof.
move=> hAgreement; split.
- exact: (@current_area_fibre_sum_agreement R X n m f u v y eta hAgreement).
- apply: (@current_area_fibre_sum_agreement R X n m f v u y eta).
  move=> x a hXY; exact: iff_sym (@hAgreement x a hXY).
Qed.

(** Source for [current_area_characteristic_fibre_extension]:
    trimming by the inverse image of B gives
    a target density with the characteristic factor
    1_B, as used in 4.1.28, p. 385.
    The trimmed partial density may have a larger
    off-B domain; no false equality of its domains
    with the original density is asserted. *)
Theorem current_area_characteristic_fibre_extension
    (R : realType) (h2 : (1+1:R)!=0) (X : choiceType) n m
    (f : X -> R_n R n)
    (u v : partial_function X (exterior_power (R_n R n) m))
    (eta zeta : partial_function (R_n R n) (exterior_power (R_n R n) m))
    (B : set (R_n R n)) (w : R_n R n -> exterior_power (R_n R n) m) :
  @is_current_area_fibre_density R X n m f u eta ->
  @is_current_area_fibre_density R X n m f v zeta ->
  is_partial_function_total_extension eta w ->
  (forall x a, B (f x) ->
    (partial_function_graph u x a <-> partial_function_graph v x a)) ->
  (forall x a, ~B (f x) -> partial_function_graph v x a -> a=0) ->
  is_partial_function_total_extension zeta
    (fun y => @CharacteristicFunction.value R (R_n R n) B y*:w y).
Proof.
move=> hEta hZeta hW hInside hOutside y a hGraph.
have hSum := (@hZeta y a).1 hGraph.
case: (pselect (B y))=> hB.
- rewrite (characteristic_on_set (@CharacteristicFunction.laws R (R_n R n) B) hB)
    scale1r.
  apply: (@hW y a).
  apply: (@hEta y a).2.
  apply: (@current_area_fibre_sum_agreement R X n m f v u y a _ hSum).
  move=> x b hXY; apply: iff_sym; apply: (@hInside x b).
  by rewrite hXY.
- rewrite (characteristic_off_set (@CharacteristicFunction.laws R (R_n R n) B) hB)
    scale0r.
  symmetry; apply: (@current_area_fibre_sum_zero R h2 X n m f v y a hSum).
  move=> x b hXY hValue; apply: (@hOutside x b _ hValue).
  by rewrite hXY.
Qed.
