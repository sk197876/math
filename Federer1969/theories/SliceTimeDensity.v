(** Federer (1969), 4.3.9 (2), p. 446: the normalized density of the
    time product is the unit time vector wedged with the original
    spatial density, against the original product variation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanCartesianMap ExteriorGrading ExteriorPowers
  CurrentSpaces CurrentDomain CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentOrientationSealed CurrentOrientationAlmost CurrentCartesianDomain
  CurrentCartesianDomainMapsSealed
  CurrentCartesianMeasureSealed CurrentCartesianOriginalDensity CurrentCartesianVectorProduct
  CurrentHomotopyUP CurrentHomotopyDomain CurrentHomotopyTimeSegment
  CurrentHomotopyTimeDensity CurrentHomotopyProductOrientation
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialFunctionBasic SliceTimeProducts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTimeDensity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N m : nat.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R N.+1).
Local Notation A := (@current_homotopy_time_domain R setT).
Local Notation hA :=
  (@current_homotopy_time_domain_open R setT (slice_time_full_interval R)).
Local Notation Time := (@current_homotopy_time_segment R setT
  (slice_time_full_interval R) h2).
Local Notation hTime := (@current_homotopy_time_representable R h2 setT
  (slice_time_full_interval R)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R N)) U x.
Local Notation V := (@current_homotopy_product_domain R N setT U).
Local Notation hV := (@current_cartesian_domain_open R 1 N A U hA hU).
Local Notation C := (@current_space R h2 N U hU m).
Local Notation CT := (current_domain R N.+1 V).
Local Notation S := (@CartesianCurrentDomain.split R 1 N A U).
Local Notation ev := (exterior_first_inclusion (R_n R 1) (@euclidean_one_embed R 1)).
Local Notation Product := (@current_cartesian_vector_product R 1 N 1 m).
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 N m U hU T.
Local Notation P := (slice_time_product T).
Hypothesis hP : @is_integration_representable_current R h2 N.+1 m.+1 V hV P.
Local Notation muP := (@NormalisedCurrent.measure R h2 N.+1 m.+1 V hV P hP).
Local Notation xiT := (@NormalisedCurrent.auxiliary_density R h2 N m U hU T hT).
Local Notation xiP := (@NormalisedCurrent.auxiliary_density R h2 N.+1 m.+1 V hV P hP).
Local Notation OT := (@CurrentOrientation.value R h2 N m U hU T hT).
Local Notation OP := (@CurrentOrientation.value R h2 N.+1 m.+1 V hV P hP).
Local Notation hMuP := (distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N.+1 m.+1 V hV P hP))).

(** Source for [slice_time_product_density_agreement]: the first
    pointwise formula in the proof of Federer 4.3.9 (2), p. 446,
    uses the original time product orientation and variation from
    4.1.8, p. 361. Supporting equality for the normalized auxiliary
    densities, which agree almost everywhere with the orientations. *)
Lemma slice_time_product_density_agreement :
  measure_almost_everywhere muP [set z : CT | xiP z = Product ev (xiT (S z).2)].
Proof.
have hVariation := @current_homotopy_product_variation R h2 N m setT
  (slice_time_full_interval R) U hU T hT hP.
have hProduct := @current_homotopy_product_orientation R h2 N m setT
  (slice_time_full_interval R) U hU T hT hP.
have hFactors := @current_cartesian_original_factor_agreement R h2 1 N 1 m
  A U hA hU Time T hTime hT.
have hPGraph := @current_orientation_normalised_agreement R h2 N.+1 m.+1
  V hV P hP.
have hTimeUnit : @euclidean_one_embed R 1 - @euclidean_one_embed R 0 =
    @euclidean_one_embed R 1.
  by apply/ffunP=> i; rewrite /euclidean_one_embed !ffunE subr0.
rewrite hTimeUnit in hProduct.
rewrite -hVariation in hProduct hFactors.
apply: (measure_almost_everywhere_mono hMuP _
  (measure_almost_everywhere_and hMuP hPGraph
    (measure_almost_everywhere_and hMuP hFactors hProduct))).
move=> z [hPz [[_ hTz] [w [hW hX]]]].
change (xiP z = Product ev (xiT (S z).2)).
have hEq : xiT (S z).2 = w := partial_function_single_valued hTz hW.
rewrite hEq.
exact: partial_function_single_valued hPz hX.
Qed.
End SliceTimeDensity.
