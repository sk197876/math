(** Federer (1969), 4.1.28, p. 385:
    translations place finitely many unsigned parameter sets
    in disjoint parts of the same R^m. The actual
    translated characteristic current is identified through the
    original translated test and Lebesgue integral, without
    a boundary-mass or regularity hypothesis on the set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanAdditiveGroup EuclideanLebesgueDimensions
  EuclideanLebesgueTranslation EuclideanDistributionMeasureContext
  ExteriorGrading AlternatingForms AlternatingPairing CurrentSpaces CurrentEvaluation
  CurrentCharacteristicDensity CurrentTranslations CharacteristicCartesianCurrent
  PartialFunctionUP PartialFunctionExtensionality PartialFunctionPrecomposition PartialZeroExtension CovariantMeasureImage
  MeasureUP MeasurePushforward MeasureBijectionUP PushforwardMeasurabilityTransfer
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence InjectiveSubsetIntegralTransport
  RealSubsetIntegralAgreement SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [characteristic_translation_image_as_preimage]: the
    set identity for translation in 2.7.16, p. 135,
    used for the compact source gluing in 4.1.28,
    p. 385. Dimension zero is retained in this identity. *)
Lemma characteristic_translation_image_as_preimage (R : realType) n
    (offset : R_n R n) (A : set (R_n R n)) :
  (@euclidean_translation R n offset) @` A =
    (@euclidean_translation R n (-offset)) @^-1` A.
Proof.
have hInverse := @euclidean_translationK R n offset.
have hForward := @euclidean_translationK R n (-offset).
rewrite opprK in hForward.
apply/seteqP; split.
- move=> x [y hy hImage].
  change (A (@euclidean_translation R n (-offset) x)).
  by rewrite -hImage hInverse.
- move=> x hx; exists (@euclidean_translation R n (-offset) x); first exact: hx.
  exact: hForward.
Qed.

(** Source for [characteristic_translation_image_measurable]: the
    exact completed measurable image in 2.7.16, p. 135,
    used for the unsigned source of 4.1.28(3),
    p. 385. Borelness of the original set is not required. *)
Lemma characteristic_translation_image_measurable (R : realType) n
    (offset : R_n R n) (A : set (R_n R n)) :
  measure_measurable (@euclidean_lebesgue_measure R n) A ->
  measure_measurable (@euclidean_lebesgue_measure R n)
    ((@euclidean_translation R n offset) @` A).
Proof.
move=> hA.
rewrite (@characteristic_translation_image_as_preimage R n offset A).
apply: (@measure_pushforward_preimage_measurable R (R_n R n) (R_n R n)
  (@euclidean_translation R n (-offset)) (@euclidean_lebesgue_measure R n) A
  (can_inj (@euclidean_translationK R n (-offset)))).
rewrite (@euclidean_lebesgue_translation_pushforward R n (-offset)).
exact: hA.
Qed.

Section CharacteristicTranslation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n d : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation cell := (fun A hA xi => @current_characteristic_density R h2 n d
  Leb hLeb (@euclidean_distribution_measure_borel R n)
  (@euclidean_distribution_measure_compact_finite R n) A hA xi).
Local Notation value := (@current_test_value R h2 n Full hFull d).
Variable offset : X.
Variable A : set X.
Hypothesis hA : measure_measurable Leb A.
Variable xi : exterior_power X d.
Local Notation tau := (@euclidean_translation R n offset).
Local Notation B := (tau @` A).
Local Notation hB := (@characteristic_translation_image_measurable R n offset A hA).
Local Notation T := (cell A hA xi).

(** Source for [characteristic_current_translation]: the
    translated unsigned source used in 4.1.28(3), p. 385,
    is the actual smooth translation image. All coefficients
    and measurable sets are permitted; no compactness,
    normality or finite perimeter is added to this law. *)
Theorem characteristic_current_translation :
  @current_translation_pushforward R h2 n d offset T = cell B hB xi.
Proof.
have hInjective : injective tau := can_inj (@euclidean_translationK R n offset).
have hPush := @euclidean_lebesgue_translation_pushforward R n offset.
have hPreimage : tau @^-1` B = A.
  apply/seteqP; split.
  - move=> x [y hy hEqual].
    have hSame : y=x := hInjective y x hEqual.
    by rewrite -hSame.
  - move=> x hx; by exists x.
apply: (@current_values_extensional R h2 n d Full hFull)=> phi.
have hValue := @current_translation_pushforward_action R h2 n d offset T phi.
have hOriginal := @characteristic_density_subset_action R h2 n d A hA xi
  (@current_translation_test R h2 n d offset phi).
cbn zeta in hOriginal.
pose integrand := fun y : X => pairing xi (value phi y).
have hOnA (x : X) (_ : A x) :
    pairing xi (value (@current_translation_test R h2 n d offset phi) x) =
      integrand (tau x).
  by rewrite /integrand (@current_translation_test_values R h2 n d offset phi x).
have hSource := @real_subset_integral_agreement R X Leb A
  (fun x => pairing xi (value (@current_translation_test R h2 n d offset phi) x))
  (fun x => integrand (tau x))
  (@current_value R h2 n Full hFull d T
    (@current_translation_test R h2 n d offset phi))%:E hOnA hOriginal.
have hComposition : is_measure_subset_integral Leb A
    (partial_function_precompose tau (real_total_integrand integrand))
    (@current_value R h2 n Full hFull d T
      (@current_translation_test R h2 n d offset phi))%:E.
  have hCompose : partial_function_precompose tau (real_total_integrand integrand) =
      real_total_integrand (fun x => integrand (tau x)).
    apply: partial_function_graph_extensionality => x q.
    exact: (@precompose_total_integrand_graph R X X tau integrand x q).
  by rewrite hCompose.
have hTarget : is_measure_subset_integral Leb B (real_total_integrand integrand)
    (@current_value R h2 n Full hFull d T
      (@current_translation_test R h2 n d offset phi))%:E.
  apply: (@injective_image_subset_integral_iff R X X Leb Leb hLeb tau B
    (real_total_integrand integrand)
    (@current_value R h2 n Full hFull d T
      (@current_translation_test R h2 n d offset phi))%:E hInjective hPush).2.
  by rewrite hPreimage.
have hActual := @characteristic_density_subset_action R h2 n d B hB xi phi.
apply: (eq_trans hValue).
exact: EFin_inj (measure_integral_unique hTarget hActual).
Qed.
End CharacteristicTranslation.
