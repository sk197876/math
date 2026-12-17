(** Federer (1969), 4.3.11, p. 449. A band cut with two
    regular endpoints is integral. Its artificial boundary
    is supported at those two levels of the multiplier by
    4.2.1, p. 395. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  CurrentSpaces CurrentDomain CurrentBoundary CurrentIntegrationCriterion CurrentSlicesUP
  CurrentMeasurableRestriction CurrentMeasurableRestrictionIntersection CurrentMeasurableRestrictionWhole
  CurrentChartRestrictionResidual CurrentSupportLinearUnion NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentInclusions
  NormalCurrentsUP TopologicalGroupUP
  SmoothCompactSet RealMetricBackground LipschitzUP LipschitzBasic
  MeasureUP MeasureFiniteClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BandCut.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable N : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation U := (fun _ : X=>True).
Local Notation hU := (fun x : X=>fun _ : True=>@norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R N U).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation Rep d := (@is_integration_representable_current R h2 N d U hU).
Local Notation spt d := (@current_support R h2 N U hU d).
Local Notation var d P hP := (@NormalisedCurrent.measure R h2 N d U hU P hP).
Variable u : X -> R.
Hypothesis hu : continuous (fun x : XT => (u x : real_line_metric R)).
Local Notation Lo r := (@current_slice_closed_sublevel R N U u r).
Local Notation Band r s := (Lo s `\` Lo r).
Local Notation hLo d P hP r := (@current_slice_closed_sublevel_measurable R h2 N U hU u hu d P hP r).
Local Notation Low d P hP r := (@current_measurable_restriction R h2 N d U hU P hP (Lo r) (hLo d P hP r)).

(** Source for [band_measure]: supporting step for the scalar-cut boundary
    formula of Federer 4.2.1, pp. 395–396, used for the regular bands in the
    integral conclusion of 4.3.11, p. 449. *)
Local Lemma band_measure d (P : C d) (hP : Rep d P) r s :
  measure_measurable (var d P hP) (Band r s).
Proof.
have hm := distribution_representation_measure (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N d U hU P hP)).
exact: (@measure_measurable_difference R UT _ hm (Lo s) (Lo r) (hLo d P hP s) (hLo d P hP r)).
Qed.

(** Source for [slice_transverse_band_cut]: the original
    restriction of 4.1.7, p. 356, used for the scalar
    bands in the integral clause of 4.3.11, p. 449. *)
Definition slice_transverse_band_cut d (P : C d) (hP : Rep d P) r s : C d :=
  @current_measurable_restriction R h2 N d U hU P hP (Band r s) (@band_measure d P hP r s).
Local Notation Cut := slice_transverse_band_cut.

(** Source for [slice_transverse_band_cut_difference]: the
    band restriction is the difference of the two
    nested restrictions of Federer 4.1.7, p. 356. *)
Lemma slice_transverse_band_cut_difference d (P : C d) (hP : Rep d P) r s :
  r<=s -> Cut hP r s = Low d P hP s-Low d P hP r.
Proof.
move=> hrs.
pose S := Low d P hP s.
pose hS := @current_measurable_restriction_representable R h2 N d U hU P hP (Lo s) (hLo d P hP s).
have hm := distribution_representation_measure (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N d U hU P hP)).
pose hR := @current_measurable_restriction_set_measurable R h2 N d U hU P hP
  (Lo s) (hLo d P hP s) hS (Lo r) (hLo d P hP r).
pose hI := @measure_measurable_intersection R UT _ hm (Lo s) (Lo r) (hLo d P hP s) (hLo d P hP r).
have eI : Lo s `&` Lo r = Lo r.
  apply/seteqP; split=> x; first by case.
  by move=> hx; split=> //; exact: (le_trans hx hrs).
have eR := @current_measurable_restriction_intersection R h2 N d U hU P hP
  (Lo s) (hLo d P hP s) hS (Lo r) (hLo d P hP r) hR hI.
have eLo := @current_measurable_restriction_set_congruence R h2 N d U hU P hP
  (Lo s `&` Lo r) (Lo r) hI (hLo d P hP r) eI.
have eComp := @current_restriction_residual_complement R h2 N d U hU S hS (Lo r) hR.
pose hIc := @measure_measurable_intersection R UT _ hm (Lo s) (~` Lo r)
  (hLo d P hP s) (measure_measurable_complement (hLo d P hP r)).
have eRC := @current_measurable_restriction_intersection R h2 N d U hU P hP
  (Lo s) (hLo d P hP s) hS (~` Lo r) (measure_measurable_complement (hLo d P hP r))
  (measure_measurable_complement hR) hIc.
have eBand := @current_measurable_restriction_set_congruence R h2 N d U hU P hP
  (Lo s `&` (~` Lo r)) (Band r s) hIc (@band_measure d P hP r s) (esym (setDE (Lo s) (Lo r))).
exact: (esym (eq_trans (congr1 (fun Q => S-Q) (esym (eq_trans eR eLo)))
  (eq_trans eComp (eq_trans eRC eBand)))).
Qed.

Variable j : nat.
Local Notation m := (j.+1).
Local Notation bd := (@current_boundary R h2 N j U hU).
Variable K : smooth_compact_set hNX U.
Local Notation I d := (@is_integral_current_supported_in R h2 N U hU d K).
Variable (T : C m) (hT : I m T).
Let hN := (@integral_current_normal_supported R h2 N U hU K m T hT).1.
Local Notation hRep := hN.1.1.
Local Notation hBRep := hN.1.2.
Local Notation S r := (@current_slice_plus R h2 N j U hU u hu T hRep hBRep r).

(** Source for [slice_transverse_band_cut_integral]: use
    the integral group of 4.1.24, p. 381, on the two
    regular cuts of Federer 4.2.1, p. 395. *)
Lemma slice_transverse_band_cut_integral r s :
  r<=s -> I m (Low m T hRep r) -> I m (Low m T hRep s) -> I m (Cut hRep r s).
Proof.
move=> hrs hr hs; rewrite (@slice_transverse_band_cut_difference _ T hRep r s hrs).
have [hZero hAdd hNeg] := @integral_current_subgroup_supported R h2 N U hU K m.
exact: (hAdd _ _ hs (hNeg _ hr)).
Qed.

(** Source for [slice_transverse_band_cut_boundary]: the
    boundary identity of the two endpoint slices of
    Federer 4.2.1, p. 395, and their support law. *)
Lemma slice_transverse_band_cut_boundary r s : r<=s ->
  spt j (bd (Cut hRep r s)-Cut hBRep r s) `<=`
    spt m T `&` ([set x | u x=r] `|` [set x | u x=s]).
Proof.
move=> hrs.
have e d : bd (Low m T hRep d)=S d+Low j (bd T) hBRep d.
  have e0 := @current_slice_plus_closed_sublevel_form R h2 N j U hU u hu T hRep hBRep d.
  by rewrite e0 subrK.
have eAlg (A B C0 D : C j) : (A+B)-(C0+D)-(B-D)=A-C0.
  rewrite !opprD opprK (addrACA A B (-C0) (-D)).
  rewrite -(addrA (A-C0) (B-D) (-B+D)).
  by rewrite (addrACA B (-D) (-B) D) addrN addNr add0r addr0.
have eB : bd (Cut hRep r s)-Cut hBRep r s=S s-S r.
  rewrite (@slice_transverse_band_cut_difference _ T hRep r s hrs)
    (@slice_transverse_band_cut_difference _ (bd T) hBRep r s hrs)
    (linB (hom_linear bd)) !e.
  exact: eAlg.
rewrite eB=> x hx.
have hLin : spt j (((-1:R)*:S r)+S s) x by rewrite scaleN1r addrC.
have [hR|hS] := @current_support_linear_union R h2 N j U hU (-1) (S r) (S s) x hLin.
- have [hU0 hT0] := @current_slice_plus_support_subset R h2 N j U hU u hu T hRep hBRep r x hR.
  by split=> //; left.
have [hU0 hT0] := @current_slice_plus_support_subset R h2 N j U hU u hu T hRep hBRep s x hS.
by split=> //; right.
Qed.
End BandCut.
