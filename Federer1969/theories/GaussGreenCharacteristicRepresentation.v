(** Federer (1969), 4.5.5 and 4.5.6, pp. 477–479. The top-degree
    characteristic current uses the restricted Euclidean volume
    and the unchanged top unit vector. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  CurrentSpaces CurrentDomain
  CurrentDensityUP CurrentIntegrationCriterion CurrentAmbientVariation
  NormalisedCurrentSealed EuclideanFullDomainMeasure EuclideanLebesgueDimensions
  EuclideanFundamentalCurrent EuclideanFundamentalCurrentVariation
  EuclideanCharacteristicCurrent EuclideanCharacteristicRestriction
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentMeasurableRestrictionIntersection MeasureUP MeasureBasic
  MeasureRestriction MeasurePushforward MeasureAlmostUP MeasureAlmostBasic
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenCharacteristicRepresentation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Local Notation FT := (current_domain R n F).
Local Notation C := (@full_current_space R h2 n n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation E := (@euclidean_fundamental_current R h2 n).
Local Notation hE := (@euclidean_fundamental_current_representable R h2 n).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation mu T hT := (@NormalisedCurrent.measure R h2 n n F hF T hT).
Local Notation xi T hT := (@NormalisedCurrent.auxiliary_density R h2 n n F hF T
  hT).
Variable A : set X.
Hypothesis hA : measure_measurable Leb A.
Local Notation At := ((set_val : FT -> X) @^-1` A).
Local Notation T := (@euclidean_characteristic_current R h2 n A hA).

(** Source for [gauss_green_characteristic_normalized_representation]:
    the normalized volume and vector used when blowing up a
    characteristic current in 4.5.5, p. 478. The underlying
    measurable restriction is the original one of 4.1.8. *)
Lemma gauss_green_characteristic_normalized_representation
    (hT : @is_integration_representable_current R h2 n n F hF T) :
  mu T hT = measure_restrict (mu E hE) At /\
  measure_almost_everywhere (mu T hT) [set x : FT | xi T hT x = top].
Proof.
move: hT; rewrite (@euclidean_characteristic_current_restriction R h2 n A hA) =>
  hT.
pose S := @euclidean_fundamental_restricted_current R h2 n A hA.
pose hAt := @euclidean_restriction_set_measurable R h2 n A hA.
have eMu := @current_measurable_restriction_variation R h2 n n F hF
  E hE At hAt hT.
split; first exact eMu.
have hOld := @euclidean_fundamental_current_auxiliary_constant R h2 n hE.
have hOldA : measure_almost_everywhere (mu S hT) [set x : FT | xi E hE x = top].
  rewrite eMu /measure_almost_everywhere /measure_restrict.
  have hMu := distribution_representation_measure
    (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n
      n F hF E hE)).
  apply: (measure_null_subset hMu _ hOld).
  by move=> x hx; exact hx.2.
have hSame := @current_measurable_restriction_density_agreement R h2 n n
  F hF E hE At hAt hT.
have hMeasure := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n n
    F hF S hT)).
apply: (measure_almost_everywhere_mono hMeasure _
  (measure_almost_everywhere_and hMeasure hSame hOldA)) => x [hSE hEt].
exact: eq_trans hSE hEt.
Qed.

(** Source for [gauss_green_characteristic_ambient_variation]:
    the original ambient variation of the characteristic top current
    is Lebesgue measure restricted to its original carrier, as in
    the volume comparison of 4.5.6, p. 479. *)
Lemma gauss_green_characteristic_ambient_variation
    (hT : @is_integration_representable_current R h2 n n F hF T) :
  @current_ambient_variation R h2 n n T hT = measure_restrict Leb A.
Proof.
rewrite /current_ambient_variation
  (gauss_green_characteristic_normalized_representation hT).1
  euclidean_fundamental_current_variation.
have h := @euclidean_full_domain_measure_ambient R n.
apply: funext=> B.
rewrite -h /measure_pushforward /measure_restrict preimage_setI.
reflexivity.
Qed.
End GaussGreenCharacteristicRepresentation.
