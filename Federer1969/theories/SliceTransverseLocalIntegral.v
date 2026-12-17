(** Federer (1969), 4.3.11, pp. 448–449: exponent-one
    bounds for the projected variation of an integral cut
    give integral slices at the prescribed level. The ordinary
    mass bound uses 4.3.2(2), pp. 438–439, and the closed
    integral classes are those of 4.2.17(2), p. 414. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  CurrentSpaces CurrentDomain CurrentDegreeTransport CurrentBoundary CurrentMassSealed
  CurrentNormalMass NormalCurrentBoundary CurrentIntegrationCriterion CurrentFiniteMassRepresentation NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentUnionInclusions NormalCurrentsUP FlatCurrentsUP
  FlatCurrentBoundary
  SmoothCompactSet LipschitzUP LipschitzBasic LipschitzNeighbourhoodRetractUP EuclideanLebesgueDimensions
  EuclideanBallVolume EuclideanClosedBallVolume MetricClosedBalls MetricOpenShrinking
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAbsoluteContinuity MeasureRestriction MeasurePushforward
  MapSliceDefinition MapSliceContinuity MapSliceSliceLaws SliceHolderNormalVariation
  SliceIntegralHolderTheorem SliceTimeDegreeTransport
  RealPower RealPowerNaturalHausdorff
  SliceTransverseNormalMassAt SliceTransverseQuotientMass SliceTransverseLocalGrowth SliceTransverseIntegralFibre.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalIntegral.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N j : nat.
Local Notation n := (j.+1).
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation U := (fun _ : E N=>True).
Local Notation hU := (fun (x:E N) (_:True)=>@norm_full_domain_interior R (E N) (NX N) x).
Local Notation UT := (current_domain R N U).
Local Notation C a := (@current_space R h2 N U hU a).
Local Notation F a := (@is_flat_current R h2 N a U hU).
Local Notation Rep a := (@is_integration_representable_current R h2 N a U hU).
Local Notation M a := (@CurrentMass.value R h2 N a U hU).
Local Notation Nm a := (@current_normal_mass R h2 N U hU a).
Local Notation bd a := (@current_boundary R h2 N a U hU).
Local Notation Tr a d e := (@current_degree_transport R h2 N U hU a d e).
Local Notation var a P hP := (@NormalisedCurrent.measure R h2 N a U hU P hP).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation Ball y r := (@metric_closed_ball R (XT n) y r).
Local Notation rad r := (@euclidean_unit_ball_volume R n*r^+n).
Variable K : smooth_compact_set (hNX N) U.
Hypothesis hK : @is_metric_lipschitz_neighbourhood_retract R (XT N) U (smooth_compact_carrier K).
Local Notation FK a := (@is_flat_current_supported_in R h2 N a U hU K).
Local Notation IK a J := (@is_integral_current_supported_in R h2 N U hU a J).
Variable f : E N->E n.
Hypothesis hf : @is_locally_metric_lipschitz R (XT N) (XT n) U f.
Variable L : R.
Hypothesis hL : @is_least_metric_lipschitz_constant R (XT N) (XT n) (smooth_compact_carrier K) f L.
Local Notation PBall y r := [set x : UT | Ball y r (f (set_val x))].
Local Notation At k P hP y S := (@is_map_slice_at R h2 N n k U hU f hf P hP y S).

(** Source for [transported_normal_mass]: supporting step for the projected
    variation bounds of the transverse case in Federer 4.3.11, pp. 448–449,
    with the integral compactness of 4.2.17(2), p. 414. *)
Local Lemma transported_normal_mass k a (e : (k+n)%N=a) (T:C a.+1)
    (hTF : FK a.+1 T) (hBF : FK a (bd a T))
    (hTM : (M a.+1 T< +oo)%E) (hBM : (M a (bd a T)< +oo)%E)
    (hTR : Rep a.+1 T) (hBR : Rep a (bd a T))
    (y : E n) (c r0 : R) (S:C k.+1) :
  0<=c -> 0<r0 ->
  (forall r,0<r -> r<r0 ->
    (var a.+1 T hTR (PBall y r)+var a (bd a T) hBR (PBall y r)<=(c*rad r)%:E)%E) ->
  At k.+1 (Tr a.+1 (k.+1+n)%N (congr1 succn (esym e)) T)
    (ex_intro _ K (@slice_time_flat_transport_supported R h2 N U hU a.+1
      (k.+1+n)%N (congr1 succn (esym e)) K T hTF)) y S ->
  (Nm k.+1 S<=(L^+n*c+L^+n*c)%:E)%E.
Proof.
move: T hTF hBF hTM hBM hTR hBR; case: a / e=> T hTF hBF hTM hBM hTR hBR.
move=> hc hr0 hP hAt.
have hAt0 : At k.+1 T (ex_intro _ K hTF) y S.
  rewrite (Prop_irrelevance (congr1 succn (esym (erefl (k+n)%N)))
    (erefl (k.+1+n)%N)) in hAt.
  exact: (@map_slice_at_proof_independent R h2 N n U hU f hf k.+1 T
    _ (ex_intro _ K hTF) y S hAt).
exact: (@slice_transverse_normal_mass_at R h2 N n k U hU T K hTF hBF hTM hBM hTR hBR
  f hf L hL y c r0 S hc hr0 hP hAt0).
Qed.

(** Source for [local_normal_mass]: supporting step for the projected
    variation bounds of the transverse case in Federer 4.3.11, pp. 448–449,
    with the integral compactness of 4.2.17(2), p. 414. *)
Local Lemma local_normal_mass k (T:C (k+j).+1)
    (hTFlat : FK (k+j).+1 T) (hBFlat : FK (k+j)%N (bd (k+j)%N T))
    (hTM : (M (k+j).+1 T< +oo)%E) (hBM : (M (k+j)%N (bd (k+j)%N T)< +oo)%E)
    (hTR : Rep (k+j).+1 T) (hBR : Rep (k+j)%N (bd (k+j)%N T))
    (w : E n) (S0 : C k) (c r0 : R) :
  0<=c -> 0<r0 ->
  (forall r,0<r -> r<r0 -> (var (k+j).+1 T hTR (PBall w r)+
    var (k+j)%N (bd (k+j)%N T) hBR (PBall w r)<=(c*rad r)%:E)%E) ->
  At k (Tr (k+j).+1 (k+n)%N (esym (addnS k j)) T)
    (ex_intro _ K (@slice_time_flat_transport_supported R h2 N U hU (k+j).+1
      (k+n)%N (esym (addnS k j)) K T hTFlat)) w S0 ->
  (Nm k S0<=(L^+n*c+L^+n*c)%:E)%E.
Proof.
move: T hTFlat hBFlat hTM hBM hTR hBR S0.
case: k=> [|l] T hTFlat hBFlat hTM hBM hTR hBR S0 hc hr0 hB.
- rewrite (Prop_irrelevance (esym (addnS 0 j)) (erefl n)).
  move=> hAt; rewrite current_normal_mass_zero_degree.
  have hAt0 : At 0%N T (ex_intro _ K hTFlat) w S0.
    exact: (@map_slice_at_proof_independent R h2 N n U hU f hf 0%N T
      _ (ex_intro _ K hTFlat) w S0 hAt).
  have hFirst r : 0<r -> r<r0 -> (var n T hTR (PBall w r)<=(c*rad r)%:E)%E.
    move=> hr hrb.
    have hMeasure := distribution_representation_measure (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 N j U hU (bd j T) hBR)).
    have h := leeD (lexx (var n T hTR (PBall w r))) (measure_nonnegative hMeasure (PBall w r)).
    rewrite adde0 in h.
    exact: (le_trans h (@hB r hr hrb)).
  have h := @slice_transverse_mass_at_level R h2 N n 0 U hU f hf K T hTFlat hTM hTR
    L hL w c r0 S0 hc hr0 hFirst hAt0.
  apply: le_trans h _; rewrite lee_fin lerDl.
  exact: (mulr_ge0 (exprn_ge0 n (least_metric_lipschitz_bound hL).1) hc).
have e : (l.+1+j)%N=(l+n)%N by rewrite addSn addnS.
rewrite (Prop_irrelevance (esym (addnS l.+1 j)) (congr1 succn (esym (esym e)))).
exact: (@transported_normal_mass l (l.+1+j)%N (esym e) T hTFlat hBFlat hTM hBM hTR hBR w c r0 S0 hc hr0 hB).
Qed.

Variable k : nat.
Local Notation a := (k+j)%N.
Local Notation b := (k+n)%N.
Variables (T : C a.+1) (hT : IK a.+1 K T).
Let hTN := @integral_current_normal_supported R h2 N U hU K a.+1 T hT.
Local Notation hN := hTN.1.
Local Notation hTFlat := (@map_slice_normal_flat R h2 N U hU a.+1 K T hTN).
Local Notation TBook := (Tr a.+1 b (esym (addnS k j)) T).
Let hTK := @slice_time_flat_transport_supported R h2 N U hU a.+1 b (esym (addnS k j)) K T hTFlat.
Let hFlat : F b TBook := ex_intro _ K hTK.
Local Notation S y := (@map_slice R h2 N n k U hU f hf TBook hFlat y).
Local Notation mu := (@slice_holder_normal_variation R h2 N n a U hU T hN f).
Variables (V : set (XT n)) (c : R).
Hypotheses (hV : open V) (hc : 0<=c)
  (hCap : forall A, A `<=` V -> measure_measurable Leb A -> (Leb A< +oo)%E ->
    (mu A<=c%:E*Leb A)%E).

(** Source for [slice_transverse_local_integral]: the integral
    transverse assertion from Federer 4.3.11, p. 449, with the
    two projected variations bounded in a target neighbourhood. *)
Theorem slice_transverse_local_integral y : V y ->
  At k TBook hFlat y (S y) /\
  exists J : smooth_compact_set (hNX N) U,
    smooth_compact_carrier K `<=` smooth_compact_carrier J /\ IK k J (S y).
Proof.
move=> hy.
have hm := (@slice_holder_normal_variation_laws R h2 N n a U hU T hN f hf K hTN.2).1.
have hGrowth := @slice_transverse_local_growth R n mu V c hCap.
have hAC := @slice_transverse_local_absolute_continuity R n mu V c hm hCap.
have [hAll _] := @federer_4_3_11_integral_holder R h2 N j k U hU K T hT f hf L hL
  V hV c 1 ltr01 (lexx _) hGrowth hAC.
pose hTM := (@normal_current_is_flat_finite_mass R h2 N a.+1 U hU T hN).2.
pose hBN := @normal_current_boundary R h2 N U hU a T hN.
pose hBM := (@normal_current_is_flat_finite_mass R h2 N a U hU (bd a T) hBN).2.
pose hTR := @current_finite_mass_representation R h2 N a.+1 U hU T hTM.
pose hBR := @current_finite_mass_representation R h2 N a U hU (bd a T) hBM.
have hBFlat := @flat_current_boundary_supported R h2 N a U hU K T hTFlat.
pose bound := L^+n*c+L^+n*c.
have hMass0 w : V w -> (Nm k (S w)<=bound%:E)%E.
  move=> hw.
  have [r0 [hr0 hR]] := @metric_open_contains_closed_ball R (XT n) V w hV hw.
  have hB r : 0<r -> r<r0 -> (var a.+1 T hTR (PBall w r)+
    var a (bd a T) hBR (PBall w r)<=(c*rad r)%:E)%E.
    move=> hr hrb.
    have hBnd : Ball w r `<=` V.
      move=> x hx; apply: hR.
      exact: ltW (le_lt_trans hx hrb).
    have hG := @hGrowth w r hr hBnd.
    have e : euclidean_unit_ball_volume R n*c*r^+n=c*rad r.
      by rewrite [euclidean_unit_ball_volume R n*c]mulrC -mulrA.
    rewrite subrK (@real_power_natural_exponent R r n (ltW hr)) e in hG.
    change (mu (Ball w r)<=(c*rad r)%:E)%E.
    exact hG.
  exact: (@local_normal_mass k T hTFlat hBFlat hTM hBM hTR hBR w (S w) c r0 hc hr0 hB
    (hAll w hw).1).
have hMass : measure_almost_everywhere_on Leb V [set w | (Nm k (S w)<=bound%:E)%E].
  have e : V `\` [set w | (Nm k (S w)<=bound%:E)%E]=set0.
    apply/seteqP; split=> w; last by [].
    by move=> [hw hNot]; exact: hNot (@hMass0 w hw).
  rewrite /measure_almost_everywhere_on e.
  exact: (measure_empty hLeb).
have [hAt [J [hKJ [hI _]]]] := @slice_transverse_integral_fibre R h2 N j k K hK
  T hT f hf L hL V hV y hy c bound hGrowth hAC hMass.
by split=> //; exists J.
Qed.
End LocalIntegral.
