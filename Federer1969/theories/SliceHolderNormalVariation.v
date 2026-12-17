(** Federer (1969), 4.3.10, p. 447: the target measure
    f#(||T||+||boundary T||) is finite and Borel regular. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentDomain CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentMassSealed NormalCurrentsUP NormalCurrentBoundary IntegralCurrentUnionInclusions CurrentIntegrationCriterion
  CurrentMassRepresentation CurrentFiniteMassRepresentation NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP
  LipschitzUP MeasureUP MeasureBasic MeasureSplit MeasurePushforward MeasureBinaryAddition
  BorelRegularMeasureUP BorelRegularMeasureAddition CountablyMeasurableUP CountablyMeasurableBasic
  MapSliceDensityMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceHolderNormalVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n m : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R N U).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation M d := (@CurrentMass.value R h2 N d U hU).
Local Notation Spt d := (@current_support R h2 N U hU d).
Local Notation rep d S hS := (@current_finite_mass_representation R h2 N d U hU S hS).
Local Notation var d S hS := (@NormalisedCurrent.measure R h2 N d U hU S (rep d S hS)).
Variable T : C m.+1.
Hypothesis hT : @is_normal_current R h2 N U hU m.+1 T.
Local Notation BT := (@current_boundary R h2 N m U hU T).
Local Notation hBT := (@normal_current_boundary R h2 N U hU m T hT).
Local Notation hTM := ((@normal_current_is_flat_finite_mass R h2 N m.+1 U hU T hT).2).
Local Notation hBTM := ((@normal_current_is_flat_finite_mass R h2 N m U hU BT hBT).2).
Variable f : X -> YT.
Local Notation fT := (fun x : UT => f (set_val x)).
Local Notation src := (fun A : set UT => (var m.+1 T hTM A + var m BT hBTM A)%E).

(** Source for [slice_holder_normal_variation]: the pushed
    sum of variations in the statement of Federer 4.3.10,
    p. 447, with the image-measure convention of
    2.4.18(1), p. 90. *)
Definition slice_holder_normal_variation : set YT -> \bar R :=
  measure_pushforward fT src.
Local Notation mu := slice_holder_normal_variation.

(** Source for [slice_holder_normal_variation_laws]: the
    measure used in Federer 4.3.10, p. 447. A finite mass
    current with compact support gives a finite Borel
    regular image variation by 2.2.17, p. 72. *)
Lemma slice_holder_normal_variation_laws
    (hf : @is_locally_metric_lipschitz R XT YT U f)
    (K : smooth_compact_set hNX U) :
  Spt m.+1 T `<=` smooth_compact_carrier K ->
  is_measure mu /\ is_borel_regular_measure mu /\
  measure_countably_measurable mu setT.
Proof.
move=> hTK.
have hBK : Spt m BT `<=` smooth_compact_carrier K.
  move=> x hx; apply: hTK; exact: current_boundary_support_subset hx.
have hSource d (S : C d) (hS : (M d S < +oo)%E) :
    is_measure (var d S hS).
  exact: (distribution_representation_measure (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N d U hU S (rep d S hS)))).
have hTm := @measure_pushforward_is_measure R UT YT fT _ (hSource _ T hTM).
have hBm := @measure_pushforward_is_measure R UT YT fT _ (hSource _ BT hBTM).
have hm : is_measure mu := measure_binary_addition_is_measure hTm hBm.
split=> //; split.
- have hRT := @map_slice_image_variation_borel_regular R h2 N n U hU f hf K
    m.+1 T (rep m.+1 T hTM) hTK hTM.
  have hRB := @map_slice_image_variation_borel_regular R h2 N n U hU f hf K
    m BT (rep m BT hBTM) hBK hBTM.
  exact: (measure_binary_addition_borel_regular hTm hBm hRT hRB).
- apply: (@finite_measurable_set_countably_measurable R YT mu setT (measure_measurable_whole hm)).
  rewrite /slice_holder_normal_variation /measure_pushforward preimage_setT.
  change ((var m.+1 T hTM setT + var m BT hBTM setT) < +oo)%E.
  rewrite -!current_represented_mass_total.
  exact: lte_add_pinfty hTM hBTM.
Qed.
End SliceHolderNormalVariation.
