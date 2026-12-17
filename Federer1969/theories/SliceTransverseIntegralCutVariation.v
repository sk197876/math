(** Federer (1969), 4.3.11, pp. 448–449. The two artificial
    boundary pieces are compact and miss the chosen fibre.
    On a target neighbourhood the cut uses only the old
    variations, so the two projected estimates give the
    exponent-one hypothesis of 4.3.10, pp. 447–448. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  CurrentSpaces CurrentDomain CurrentBoundary CurrentBoundarySupport CurrentIntegrationCriterion
  CurrentRadonSupport CurrentRepresentableLinear CurrentVariationSubadditive CurrentSlicesUP
  CurrentFiniteMassRepresentation CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  NormalCurrentsUP NormalCurrentBoundary IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentUnionInclusions
  SmoothCompactSet RealMetricBackground LipschitzUP LipschitzBasic MetricClosedBalls
  MeasureUP MeasureBasic MeasureAlmostBasic MeasureRestriction MeasureNullModification MeasurePushforward
  EuclideanLebesgueDimensions SliceHolderNormalVariation SliceTransverseCompactBoundary
  SliceTransverseIntegralCutBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BandVariation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n j : nat.
Local Notation m := (j.+1).
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation U := (fun _ : X=>True).
Local Notation hU := (fun x : X=>fun _ : True=>@norm_full_domain_interior R X (NX N) x).
Local Notation UT := (current_domain R N U).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation Rep d := (@is_integration_representable_current R h2 N d U hU).
Local Notation spt d := (@current_support R h2 N U hU d).
Local Notation var d P hP := (@NormalisedCurrent.measure R h2 N d U hU P hP).
Local Notation avar d P hP := (@CurrentOpenAmbientVariation.value R h2 N d U hU P hP).
Local Notation bd := (@current_boundary R h2 N j U hU).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variables (u : X->R) (f : X->Y).
Hypotheses (hu : continuous (fun x : XT N => (u x : real_line_metric R)))
  (hf : continuous (fun x : XT N => (f x : XT n))).
Variables r s : R.
Local Notation band := ((@current_slice_closed_sublevel R N U u s) `\`
  (@current_slice_closed_sublevel R N U u r)).
Local Notation Cut d P hP := (@slice_transverse_band_cut R h2 N u hu d P hP r s).
Local Notation APre B := (f @^-1` B).
Local Notation DPre B := [set x : UT | B (f (set_val x))].
Variable A : set (XT N).

(** Source for [band_restricted_variation]: supporting step for the transverse
    mass and boundary density assumptions of Federer 4.3.11, p. 448, applied
    to a regular scalar cut. *)
Local Lemma band_restricted_variation d (P : C d) (hP : Rep d P) (hQ : Rep d (Cut d P hP)) B :
  (forall x : UT, spt d P (set_val x) -> band x -> A (set_val x)) ->
  (var d (Cut d P hP) hQ (DPre B)<=avar d P hP (APre B `&` (A `&` spt d P)))%E.
Proof.
move=> hA.
rewrite /slice_transverse_band_cut current_measurable_restriction_variation.
rewrite /measure_restrict (current_open_ambient_variation_actual hP) /measure_pushforward.
have hm := distribution_representation_measure (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N d U hU P hP)).
pose S := [set x : UT | spt d P (set_val x)].
have e : var d P hP (band `&` (DPre B))=var d P hP ((band `&` (DPre B)) `&` S).
  apply: (@measure_null_modification_value R UT _ hm _ _ (~` S)).
  - exact: (@current_radon_outside_support_null R h2 N d U hU P hP).
  move=> x hx; split; last by case.
  move=> h; split=> //; exact: (contrapT hx).
rewrite e.
apply: (@measure_mono R UT _ hm)=> x [[hb hx] hxS].
by split=> //; split; [exact: (@hA x hxS hb)|exact: hxS].
Qed.

Variable K : smooth_compact_set (hNX N) U.
Local Notation I d := (@is_integral_current_supported_in R h2 N U hU d K).
Variable (T : C m) (hT : I m T).
Let hNT := (@integral_current_normal_supported R h2 N U hU K m T hT).1.
Local Notation hRep := hNT.1.1.
Local Notation hBRep := hNT.1.2.
Local Notation Q := (Cut m T hRep).
Local Notation P := (Cut j (bd T) hBRep).
Hypothesis hQ : I m Q.
Let hNQ := (@integral_current_normal_supported R h2 N U hU K m Q hQ).1.
Local Notation hBQ := (@normal_current_boundary R h2 N U hU j Q hNQ).
Local Notation hQR := (@current_finite_mass_representation R h2 N m U hU Q
  (@normal_current_is_flat_finite_mass R h2 N m U hU Q hNQ).2).
Local Notation hBQR := (@current_finite_mass_representation R h2 N j U hU (bd Q)
  (@normal_current_is_flat_finite_mass R h2 N j U hU (bd Q) hBQ).2).
Local Notation mq := (@slice_holder_normal_variation R h2 N n j U hU Q hNQ f).
Variables (z : XT n) (c d : R).
Hypotheses (hrs : r<=s)
  (hBand : forall x : UT, spt m T (set_val x) -> band x -> A (set_val x))
  (hAvoid : forall x, spt m T x -> f x=z -> u x<>r /\ u x<>s)
  (hInterior : forall B : set (XT n), measure_measurable Leb B -> (Leb B< +oo)%E ->
    (avar m T hRep (APre B `&` (A `&` spt m T))<=c%:E*Leb B)%E)
  (hBoundary : forall B : set (XT n), measure_measurable Leb B -> (Leb B< +oo)%E ->
    (avar j (bd T) hBRep (APre B `&` (A `&` spt j (bd T)))<=d%:E*Leb B)%E).

(** Source for [slice_transverse_band_cut_variation]:
    discard the two compact artificial cuts near the
    prescribed fibre in Federer 4.3.11, p. 449. This uses
    the current support of 4.1.7, pp. 357–358, and the
    projected normal variation of 4.3.10, p. 447. *)
Theorem slice_transverse_band_cut_variation :
  exists V : set (XT n), open V /\ V z /\
    forall B, B `<=` V -> measure_measurable Leb B -> (Leb B< +oo)%E ->
      (mq B<=(c+d)%:E*Leb B)%E.
Proof.
pose E := bd Q-P.
pose D := spt m T `&` ([set x | u x=r] `|` [set x | u x=s]).
have hD : @compact (XT N) D.
  apply: (compact_closedI hNT.2); apply: closedU.
  - exact: ((@continuous_closedP (XT N) (real_line_metric R) u).1 hu _
      (compact_closed (@metric_hausdorff R (real_line_metric R)) (@compact_set1 (real_line_metric R) r))).
  exact: ((@continuous_closedP (XT N) (real_line_metric R) u).1 hu _
    (compact_closed (@metric_hausdorff R (real_line_metric R)) (@compact_set1 (real_line_metric R) s))).
have hD0 x : D x -> f x<>z.
  move=> [hx hx0] hxz; have [hR hS] := @hAvoid x hx hxz.
  by case: hx0.
have [e [he hV]] := @slice_transverse_avoid_compact_levels R (XT N) (XT n) D f z hD hf hD0.
pose V := [set y : XT n | mdist z y<e].
have hOpen := @metric_open_ball_open R (XT n) z e.
have hz : V z by change (is_true (mdist z z<e)); rewrite mdistxx.
exists V; split=> //; split=> // B hBV hB hFin.
pose hPR : Rep j P := ltac:(rewrite /slice_transverse_band_cut; exact: current_measurable_restriction_representable).
pose hER := @represented_current_difference R h2 N j U hU (bd Q) P hBQR hPR.
have hE := @slice_transverse_band_cut_boundary R h2 N u hu j K T hT r s hrs.
have hE0 : var j E hER (DPre B)=0%E.
  have hm := distribution_representation_measure (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N j U hU E hER)).
  apply: (@measure_null_subset R UT _ hm _ [set x : UT | ~spt j E (set_val x)] _
    (@current_radon_outside_support_null R h2 N j U hU E hER)).
  move=> x hx hs.
  apply: (@hV (set_val x) (@hE (set_val x) hs)).
  exact: ltW (@hBV _ hx).
have hBandBd (x : UT) : spt j (bd T) (set_val x) -> band x -> A (set_val x).
  move=> hx hb; exact: (@hBand x (@current_boundary_support_subset R h2 N j U hU T _ hx) hb).
have hBcut := le_trans (@band_restricted_variation j (bd T) hBRep hPR B hBandBd) (@hBoundary B hB hFin).
have hQcut := le_trans (@band_restricted_variation m T hRep hQR B hBand) (@hInterior B hB hFin).
have hSub (S : C j) (eS : S=E+P) (hS : Rep j S) :
    (var j S hS (DPre B)<=var j E hER (DPre B)+var j P hPR (DPre B))%E.
  subst S; exact: (@current_variation_subadditive R h2 N j U hU E P hER hPR hS (DPre B)).
have hBS : bd Q=E+P by rewrite /E subrK.
have hBd := @hSub (bd Q) hBS hBQR.
rewrite hE0 add0e in hBd.
change ((var m Q hQR (DPre B)+var j (bd Q) hBQR (DPre B))<=(c+d)%:E*Leb B)%E.
apply: le_trans (leeD hQcut (le_trans hBd hBcut)) _.
have hL : Leb B \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative hLeb B)).
by rewrite -(fineK hL) -!EFinM -EFinD -mulrDl.
Qed.
End BandVariation.
