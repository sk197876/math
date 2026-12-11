(** Federer (1969), 4.2.29, p. 435. If two positive
    orientations are proportional by a negative coefficient
    on an open patch, their original variation on that
    patch is zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  ComplexEuclideanCoordinates ExteriorGrading ExteriorMaps ComplexOrientation
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion CurrentOpenRestriction
  CurrentLocalOpenTraceRepresentation CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentScaledVariationAndOrientation
  CurrentAmbientOpenTrace NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP HolomorphicChainUP
  HolomorphicOpenPositiveTrace
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureScaleIntegral
  MeasureRestriction MeasurePushforward.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicNegativeBlockCoefficient.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation X := (R_n R (n+n)).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm hB).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hB)).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Local Notation p := (m+m)%N.
Local Notation image := (@exterior_power_map R X XR (hom_as_linear unpair) p).
Local Notation Positive x := (@positive_complex_vector R CX p (image x)).
Variables W U : set CX.
Local Notation WR := (unpair @^-1` W).
Local Notation UR := (unpair @^-1` U).
Hypothesis hW : forall x, WR x -> norm_domain_interior NX WR x.
Local Notation WT := (current_domain R (n+n) WR).
Local Notation C := (@current_space R h2 (n+n) WR hW p).
Local Notation Rep := (@is_integration_representable_current R h2 (n+n) p WR
  hW).
Local Notation mu Q hQ := (@NormalisedCurrent.measure R h2 (n+n) p WR hW Q hQ).
Local Notation eta Q hQ := (@NormalisedCurrent.auxiliary_density R h2 (n+n) p
  WR hW Q hQ).
Local Notation var Q hQ := (@CurrentOpenAmbientVariation.value R h2 (n+n) p
  WR hW Q hQ).
Local Notation HolPos Q := (@is_holomorphic_chain_positive R n h2 W hW U m Q).
Variable V : set X.
Hypothesis hV : forall x, V x -> norm_domain_interior NX V x.
Hypotheses (hVW : V `<=` WR) (hVU : V `<=` UR).
Local Notation VT := (current_domain R (n+n) V).
Local Notation D := (@current_space R h2 (n+n) V hV p).
Local Notation restrict := (@current_open_restriction R h2 (n+n) p V WR hV hW
  hVW).
Local Notation RepV := (@is_integration_representable_current R h2 (n+n) p V
  hV).
Local Notation nu Q hQ := (@NormalisedCurrent.measure R h2 (n+n) p V hV Q hQ).
Local Notation xi Q hQ := (@NormalisedCurrent.auxiliary_density R h2 (n+n) p
  V hV Q hQ).

(** Source for [normalized_positive_restriction]: the normalized positivity
  of an open restriction, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma normalized_positive_restriction (P : C) (hP : Rep P)
    (hQ : RepV (restrict P)) : HolPos P ->
  measure_almost_everywhere (nu (restrict P) hQ) [set x | Positive (xi
  (restrict P) hQ x)].
Proof.
move=> /(@holomorphic_chain_positive_representative R h2 n m W hW P hP U) hPos.
apply: (@holomorphic_open_normalized_positive R h2 n m W hW P hP V hV hVW hQ).1.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws
    R h2 (n+n) p WR hW P hP)).
apply: (@measure_null_subset R WT (mu P hP) hm _ _ _ hPos).
by move=> x [hx hn]; split=> //; exact: hVU hx.
Qed.

(** Source for [holomorphic_negative_coefficient_null]: a
    negative scalar equating two positive original orientations
    in Federer 4.2.29, p. 435 forces zero mass on the patch. *)
Theorem holomorphic_negative_coefficient_null (T P : C) (hT : Rep T) (hP :
  Rep P) (c : R) :
  HolPos T -> HolPos P -> c < 0 -> restrict T = c *: restrict P -> var P hP V
  = 0%E.
Proof.
move=> hPosT hPosP hc eT.
pose hR := @current_local_open_restriction_representable R h2 (n+n) p
  V WR hV hW hVW P hP.
pose hS := @current_local_open_restriction_representable R h2 (n+n) p
  V WR hV hW hVW T hT.
have hPP := @normalized_positive_restriction P hP hR hPosP.
have hTP := @normalized_positive_restriction T hT hS hPosT.
move: hS hTP; rewrite eT=> hS hTP.
pose R0 := restrict P.
pose S := c *: R0.
pose gamma := nu R0 hR.
pose delta := nu S hS.
have hScale := @current_scaled_variation R h2 (n+n) p V hV R0 hR c hS.
have hNeg := @current_scaled_negative_orientation R h2 (n+n) p V hV R0 hR c
  hS hc.
have hN : measure_almost_everywhere delta [set x | Positive (xi R0 hR x)].
  rewrite /delta hScale.
  exact: measure_scale_almost_everywhere hPP.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws
    R h2 (n+n) p V hV S hS)).
have hNull : measure_almost_everywhere delta set0.
  apply: (@measure_almost_everywhere_mono R VT delta hm _ _ _
    (measure_almost_everywhere_and hm hN (measure_almost_everywhere_and hm
  hTP hNeg))).
  move=> x [hP0 [hS0 hX]].
  have hNegative : Positive (-xi R0 hR x).
    by rewrite -hX.
  apply: (@positive_complex_vector_opposite_impossible R CX p (image (xi R0
  hR x)) hP0).
  by rewrite -linearN.
have hZero : delta setT = 0%E by move: hNull; rewrite
  /measure_almost_everywhere setC0.
have hGamma : gamma setT = 0%E.
  have hC : c != 0 by rewrite -oppr_eq0; apply: lt0r_neq0; rewrite oppr_gt0.
  have hAbs : (`|c|%:E != 0)%E.
    apply/eqP=> e; have h0 := EFin_inj e.
    by move: hC; rewrite -normr_eq0 h0 eqxx.
  apply/eqP; move/eqP: hZero.
  by rewrite /delta hScale /measure_scale mule_eq0 (negbTE hAbs).
have hTrace := @current_ambient_open_restriction_trace R h2 (n+n) p WR V
  hW hV hVW P hP hR.
have e : measure_restrict (var P hP) V setT = var P hP V.
  by rewrite /measure_restrict setIT.
rewrite -e -hTrace (@current_open_ambient_variation_actual R h2 (n+n) p V hV
  R0 hR)
  /measure_pushforward preimage_setT; exact hGamma.
Qed.
End HolomorphicNegativeBlockCoefficient.
