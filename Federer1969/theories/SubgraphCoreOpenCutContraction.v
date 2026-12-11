(** Federer (1969), 4.5.9(5), p. 492. Smooth contraction commutes
    with the actual measurable restriction to the open ball used
    for the horizontal pushforward. Both currents live in the
    original ambient open domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms
  InnerNorm NormMetric RealNormUP NormDifferentialUP HilbertFormCompactness
  CurrentSpaces CurrentDomain CurrentContraction CurrentContractionSupport
  CurrentIntegrationCriterion CurrentSupportAgreement
  CurrentCoefficientNorms CurrentMeasurableProducts
  CurrentMeasurableProductCoefficients CurrentMeasurableMultiplierRepresentation
  CurrentMeasurableSmoothAgreement CurrentCoefficientCompleteness
  CurrentRepresentedDensityVariation OpenCurrentDensityUP
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentSlicesUP CurrentSliceFlatLength CurrentOpenCarriedRestriction
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  NormalisedCurrentSealed DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic
  MeasureDensityUP MeasureDensity MeasureDensityNullSets MeasureRestriction
    MeasurePushforward
  SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreOpenCutContraction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k j : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm
  (@euclidean_inner_productP R n))).
Variable V : set XT.
Hypothesis hV : forall x, V x -> norm_domain_interior NX V x.
Local Notation VT := (current_domain R n V).
Local Notation C m := (@current_space R h2 n V hV m).
Local Notation rep m := (@is_integration_representable_current R h2 n m V hV).
Local Notation mu m T hT := (@NormalisedCurrent.measure R h2 n m V hV T hT).
Local Notation xi m T hT := (@NormalisedCurrent.auxiliary_density R h2 n m V hV
  T hT).
Local Notation cut m T hT B hB :=
  (@current_measurable_restriction R h2 n m V hV T hT B hB).
Local Notation product := (@current_density_form_contraction R h2 n k j).
Variable phi : @current_smooth_space R h2 n V hV k.
Local Notation c := (@current_contraction R h2 n k j V hV phi).
Local Notation a x := (@current_smooth_value R h2 n V hV k phi (set_val x)).
Local Notation w T hT x := (@current_vector_mass R h2 n j
  (product (xi (k+j) T hT x) (a x))).

(** Source for [subgraph_core_smooth_contraction_variation]: the
    original variation of a smooth contraction is the mass of its
    contraction density with respect to the original source
    variation, by 4.1.7. This identifies the carrier for p. 492. *)
Lemma subgraph_core_smooth_contraction_variation (T : C (k+j)) (hT : rep (k+j)
  T) :
  exists hQ : rep j (c T), is_measure_density (mu (k+j) T hT)
    (real_total_integrand (fun x : VT => w T hT x)) (mu j (c T) hQ).
Proof.
pose hField := @current_smooth_form_variation_summable R h2 n k j V hV T hT phi.
have hRep := @current_measurable_multiplier_representation R h2 n (k+j) j
  V hV (A_m X R^o k) (@current_form_comass R h2 n k)
  (@current_form_comass_real_norm R h2 n k) (@current_form_separable R h2 n k)
  product (@current_density_form_contraction_bounded R h2 n k j) T hT
  (fun x : VT => a x) hField.
change (@is_current_integration_representation R h2 n j V hV
  (@current_measurable_contraction R h2 n k j V hV T hT (fun x : VT => a x)
    hField)
  (mu (k+j) T hT) (fun x : VT => product (xi (k+j) T hT x) (a x))) in hRep.
rewrite current_measurable_contraction_smooth_agreement in hRep.
have hQ : rep j (c T).
  exists (mu (k+j) T hT), (fun x : VT => product (xi (k+j) T hT x) (a x)).
  exact hRep.
have hLocal : @is_locally_integrable_open_current_density R h2 n j V
    (mu (k+j) T hT) (fun x : VT => product (xi (k+j) T hT x) (a x)).
  exact: conj (distribution_representation_weak_measurable hRep)
    (distribution_representation_compact_norm hRep).
have hVar := @current_represented_original_variation R h2 n j V hV
  _ (distribution_representation_measure hRep)
    (distribution_representation_radon hRep)
  _ hLocal (c T) hRep hQ.
exists hQ; rewrite hVar.
exact: measure_with_density_laws.
Qed.

Variable W : set XT.
Hypothesis hW : open W.
Local Notation B := [set x : VT | W (set_val x)].
Variable T : C (k+j).
Variable hT : rep (k+j) T.
Hypothesis hB : measure_measurable (mu (k+j) T hT) B.
Local Notation U := (cut (k+j) T hT B hB).
Variable hQ : rep j (c T).
Hypothesis hBQ : measure_measurable (mu j (c T) hQ) B.

(** Source for [subgraph_core_smooth_contraction_open_cut]: the
    same horizontal contraction may be restricted before or after
    selecting the actual open ball on p. 492. The auxiliary
    local support condition is proved on every supported test. *)
Lemma subgraph_core_smooth_contraction_open_cut :
  c U = cut j (c T) hQ B hBQ.
Proof.
have hU := @current_measurable_restriction_representable R h2 n (k+j) V hV T hT
  B hB.
have [hP hDensity] := subgraph_core_smooth_contraction_variation hU.
have hGerm : @current_support R h2 n V hV j (c T - c U) `<=` V `\` W.
  apply: (@current_support_difference_agreement R h2 n j V hV (c T) (c U) W hW).
  move=> psi hPsi; rewrite !current_contraction_evaluation.
  symmetry; apply: current_measurable_restriction_test_inside=> x hx.
  apply: hPsi.
  exact: (@current_test_form_product_support_subset R h2 n k j
    V hV phi psi (set_val x) hx).
have hN := @NormalisedCurrent.laws R h2 n (k+j) V hV U hU.
have hLaw := normalised_distribution_representation_laws hN.
have hm := distribution_representation_measure hLaw.
have hNull : mu (k+j) U hU (~` B) = 0%E.
  rewrite (@current_measurable_restriction_variation R h2 n (k+j) V hV T hT B hB
    hU)
    /measure_restrict setICr.
  exact: measure_empty (distribution_representation_measure
    (normalised_distribution_representation_laws (@NormalisedCurrent.laws
      R h2 n (k+j) V hV T hT))).
have hVar0 : @CurrentOpenAmbientVariation.value R h2 n j V hV (c U) hP (~` W) =
  0%E.
  rewrite current_open_ambient_variation_actual /measure_pushforward
    preimage_setC.
  exact: (measure_density_null_set hm hDensity hNull).
symmetry.
exact: (@current_open_carried_restriction R h2 n j V W hV hW
  (c T) (c U) hQ hP hBQ hGerm hVar0).
Qed.
End SubgraphCoreOpenCutContraction.
