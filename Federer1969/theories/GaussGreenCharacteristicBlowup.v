(** Federer (1969), 4.5.5–6, pp. 478–479. The rescaled top
    characteristic current is the current of the actual dilated
    measurable set, and its boundary is the rescaled original boundary. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading FiniteExteriorPowers FiniteCoordinates
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness
  EuclideanAdditiveGroup EuclideanLebesgueDimensions
  EuclideanCharacteristicCurrent
  EuclideanCharacteristicTranslation MeasureUP CurrentSpaces CurrentBoundary
  CurrentTranslations CurrentDilation CurrentPushforwardBoundary
  CurrentPushforwardDataIndependence GaussGreenCharacteristicDilation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenCharacteristicBlowup.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := (j.+1).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation C := (@current_space R h2 n F hF n).
Local Notation bd := (@current_boundary R h2 n j F hF).
Local Notation char A hA := (@euclidean_characteristic_current R h2 n A hA).
Variable (a : X) (r : R).
Hypothesis hr : 0 < r.
Local Notation tau := (@euclidean_translation R n (-a)).
Local Notation dil := (@current_dilation_map R n r).
Local Notation shift k := (@current_translation_pushforward R h2 n k (-a)).
Local Notation scale k := (@current_dilation R h2 n k r hr).

(** Source for [gauss_green_characteristic_blowup_measurable]: the
    completed measurable image used in the rescaling of 4.5.6, p. 479. *)
Lemma gauss_green_characteristic_blowup_measurable (A : set X) :
  measure_measurable Leb A -> measure_measurable Leb (dil @` (tau @` A)).
Proof.
move=> hA; apply: (@gauss_green_characteristic_dilation_measurable R n r hr).
exact: (@characteristic_translation_image_measurable R n (-a) A hA).
Qed.

(** Source for [gauss_green_characteristic_blowup]: the actual
    characteristic current of the image by x ↦ r(x−a), as used
    in the proof of Federer 4.5.6, p. 479. *)
Lemma gauss_green_characteristic_blowup (A : set X)
    (hA : measure_measurable Leb A) :
  scale n (shift n (char A hA)) =
    char (dil @` (tau @` A)) (gauss_green_characteristic_blowup_measurable hA).
Proof.
have eShift := @characteristic_current_translation R h2 n n (-a) A hA
  (e_lambda (@coordinate_basis R n) (ord_tuple n)).
pose hTau := @characteristic_translation_image_measurable R n (-a) A hA.
change (shift n (char A hA) = char (tau @` A) hTau) in eShift.
have eA : @gauss_green_characteristic_dilation_measurable R n r hr (tau @` A)
  hTau =
    gauss_green_characteristic_blowup_measurable hA by exact: Prop_irrelevance.
rewrite eShift -eA.
exact: (@gauss_green_characteristic_dilation R h2 n r hr (tau @` A) hTau).
Qed.

(** Source for [gauss_green_blowup_boundary]: boundary commutes with
    the actual rescaling, by the original pushforward identity in
    4.1.7, as used in Federer 4.5.6, p. 479. *)
Lemma gauss_green_blowup_boundary (T : C) :
  bd (scale n (shift n T)) = scale j (shift j (bd T)).
Proof.
have eShift := @current_pushforward_boundary R h2 n n j F F hF hF
  T tau (fun _ _ => Logic.I) (@current_translation_smooth R n (-a))
  (@current_translation_proper R h2 n n (-a) T).
have eDilation := @current_pushforward_boundary R h2 n n j F F hF hF
  (shift n T) dil (@current_dilation_image R n r) (@current_dilation_smooth R n
    r)
  (@current_dilation_proper R h2 n n r hr (shift n T)).
have hShift : bd (shift n T) = shift j (bd T).
  apply: (eq_trans eShift _).
  exact: current_pushforward_data_independent.
have hDilation : bd (scale n (shift n T)) = scale j (bd (shift n T)).
  apply: (eq_trans eDilation _).
  exact: current_pushforward_data_independent.
by rewrite hDilation hShift.
Qed.
End GaussGreenCharacteristicBlowup.
