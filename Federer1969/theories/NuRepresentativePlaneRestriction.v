(** Federer (1969), 4.2.26, p. 430. The actual closed restrictions
    used to decompose a rectifiable representative on affine planes
    retain its variation and are again rectifiable. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct IsotropyGroupTopology CurrentDomain CurrentSpaces
  CurrentSupportGeometry
  CurrentWholeSupportClosed CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentSlicesUP FlatBoxRigidityBoundaryMass FlatBoxRigiditySpace
  IntegralCurrentClassesUP FlatChainsModNuSlice
  AdmissibleDeformationRectifiableIndex MeasureUP MeasureBasic MeasureSplit
  MeasureFiniteClosure MeasurePushforward MeasureRestriction TopologicalBorel
  HausdorffMeasure
  NormalTopCoefficient NuRepresentativeDefinition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuClosedRestriction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation hU := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R n setT).
Local Notation C := (@current_space R h2 n setT hU m).
Local Notation rep := (@is_integration_representable_current R h2 n m setT hU).
Local Notation rect := (@is_rectifiable_current R h2 n setT hU m).
Local Notation spt := (@current_support R h2 n setT hU m).
Local Notation Gamma T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n m setT hU T hT).
Variable T : C.
Hypothesis hT : rep T.
Variable H : set XT.
Hypothesis hH : closed H.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m setT hU T hT).
Local Notation B := (@set_val XT setT @^-1` H : set UT).

(** Source for [nu_closed_restriction_measurable]: any closed restriction
    in the affine decomposition of Federer 4.2.26, p. 430, is measurable
    for the original variation of 4.1.7, p. 358. *)
Lemma nu_closed_restriction_measurable : measure_measurable mu B.
Proof.
apply: (@current_slice_borel_set_measurable R h2 n setT hU m T hT B).
apply: closed_borel_set.
exact: (@continuous_closedP UT XT set_val).1
  (@set_type_val_continuous XT setT) H hH.
Qed.

(** Source for [nu_closed_restriction]: the original restriction to the
    literal closed set in the proof of Federer 4.2.26, p. 430. *)
Definition nu_closed_restriction : C :=
  @current_measurable_restriction R h2 n m setT hU T hT B
    nu_closed_restriction_measurable.

(** Source for [nu_closed_restriction_complement_measurable]: the open
    complement in the affine decomposition, Federer 4.2.26, p. 430. *)
Lemma nu_closed_restriction_complement_measurable :
  measure_measurable mu (~` B).
Proof.
exact: measure_measurable_complement nu_closed_restriction_measurable.
Qed.

(** Source for [nu_closed_restriction_complement]: the error after the
    closed cut is the actual complementary restriction, by 4.1.7, p. 356,
    supporting Federer 4.2.26, p. 430. *)
Lemma nu_closed_restriction_complement :
  T - nu_closed_restriction =
  @current_measurable_restriction R h2 n m setT hU T hT (~` B)
    nu_closed_restriction_complement_measurable.
Proof.
have hSum := @current_measurable_restriction_complement_pair R h2 n m
  setT hU T hT B (~` B) nu_closed_restriction_measurable
  nu_closed_restriction_complement_measurable
  (fun z => conj (fun h1 h2 => h2 h1) (@contrapT _)).
apply/eqP; rewrite subr_eq; apply/eqP.
by rewrite addrC.
Qed.

(** Source for [nu_closed_restriction_rectifiable]: by the open
    restriction property of 4.1.28(5), p. 385, and 4.1.24, p. 381,
    the closed cut of a rectifiable current remains rectifiable.
    This gives the pieces used by Federer 4.2.26, p. 430. *)
Lemma nu_closed_restriction_rectifiable : rect T -> rect nu_closed_restriction.
Proof.
move=> hRect.
have hO := @rectifiable_current_open_restriction R h2 n setT hU m T hT
  (~` H) (closed_openC hH) nu_closed_restriction_complement_measurable hRect.
have hD := @nu_flat_global_rect_sub R h2 n setT hU m _ _ hRect hO.
rewrite -nu_closed_restriction_complement opprB addrC subrK in hD.
exact: hD.
Qed.

(** Source for [nu_closed_restriction_support]: the closed affine
    cut remains supported in its plane or closed family of planes,
    supporting Federer 4.2.26, p. 430. *)
Lemma nu_closed_restriction_support : spt nu_closed_restriction `<=` H.
Proof.
apply: (@flat_box_restriction_support_closed R h2 n m setT hU T hT
  B nu_closed_restriction_measurable H hH).
by move=> z hz.
Qed.

(** Source for [nu_closed_restriction_remainder_support]: if a closed
    union carries T, removing its first closed part leaves a current
    supported on the second closed part, Federer 4.2.26, p. 430. *)
Lemma nu_closed_restriction_remainder_support (D : set XT) : closed D ->
  spt T `<=` H `|` D -> spt (T - nu_closed_restriction) `<=` D.
Proof.
move=> hD hSupp; rewrite nu_closed_restriction_complement.
apply: (@flat_box_restriction_support_trace R h2 n m setT hU T hT
  (~` B) nu_closed_restriction_complement_measurable D hD
  (@current_whole_support_closed R h2 n m hU T)).
move=> z hz hs; have [hh|hd] := hSupp (set_val z) hs.
- exact: False_rect _ (hz hh).
exact: hd.
Qed.

(** Source for [nu_closed_restriction_variation]: exact ambient
    variation of the closed part, including all outer-measure sets,
    by 4.1.7, p. 358, supporting Federer 4.2.26, p. 430. *)
Lemma nu_closed_restriction_variation (hS : rep nu_closed_restriction) :
  Gamma nu_closed_restriction hS = measure_restrict (Gamma T hT) H.
Proof.
rewrite !current_open_ambient_variation_actual.
rewrite /nu_closed_restriction current_measurable_restriction_variation.
apply: funext=> A.
by rewrite /measure_pushforward /measure_restrict preimage_setI.
Qed.

(** Source for [nu_closed_restriction_remainder_variation]: exact
    ambient variation of the complementary part, from 4.1.7, p. 358,
    in the decomposition for Federer 4.2.26, p. 430. *)
Lemma nu_closed_restriction_remainder_variation
    (hS : rep (T - nu_closed_restriction)) :
  Gamma (T - nu_closed_restriction) hS = measure_restrict (Gamma T hT) (~` H).
Proof.
move: hS; rewrite nu_closed_restriction_complement=> hS.
rewrite !current_open_ambient_variation_actual
  current_measurable_restriction_variation.
apply: funext=> A.
by rewrite /measure_pushforward /measure_restrict preimage_setI preimage_setC.
Qed.

(** Source for [nu_closed_restriction_representative]: both parts of
    the closed cut keep the representative bound in Federer 4.2.26,
    p. 430, because each ordinary variation is a restriction. *)
Lemma nu_closed_restriction_representative nu :
  @nu_representative R h2 n setT hU nu m T ->
  @nu_representative R h2 n setT hU nu m nu_closed_restriction /\
  @nu_representative R h2 n setT hU nu m (T - nu_closed_restriction).
Proof.
move=> hRep.
have hR := nu_closed_restriction_rectifiable hRep.1.
have hD := @nu_flat_global_rect_sub R h2 n setT hU m _ _ hRep.1 hR.
pose hS := @current_measurable_restriction_representable R h2 n m setT hU
  T hT B nu_closed_restriction_measurable.
have hDS : rep (T - nu_closed_restriction).
  rewrite nu_closed_restriction_complement.
  exact: current_measurable_restriction_representable.
have hm := @current_open_ambient_variation_measure R h2 n m setT hU T hT.
have hBound := @nu_representative_bound R h2 n setT hU nu m T hRep hT.
split.
- split; first exact: hR.
  exists hS=> A; rewrite (nu_closed_restriction_variation hS).
  exact: (le_trans (measure_mono hm (@subIsetr _ H A)) (hBound A)).
split; first exact: hD.
exists hDS=> A; rewrite (nu_closed_restriction_remainder_variation hDS).
exact: (le_trans (measure_mono hm (@subIsetr _ (~` H) A)) (hBound A)).
Qed.
End NuClosedRestriction.
