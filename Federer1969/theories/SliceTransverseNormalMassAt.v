(** Federer (1969), 4.3.11, p. 449: the transverse estimates on the
    projected interior and boundary variations bound the normal
    mass of the slices. The boundary passes through the slice by
    4.3.1, p. 437. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  EuclideanLebesgueDimensions EuclideanBallVolume SmoothCompactSet LipschitzUP
  MetricClosedBalls CurrentSpaces CurrentDomain CurrentBoundary NormalCurrentsUP
  CurrentMassSealed CurrentFiniteMassHomogeneity CurrentIntegrationCriterion
  NormalisedCurrentSealed FlatCurrentsUP MeasureUP MeasureBasic
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  MapSliceDefinition MapSliceSliceLaws SliceTransverseQuotientMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalMassAt.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation m := (k.+1+n)%N.
Local Notation d := (k+n)%N.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (NX N) U x.
Local Notation UT := (current_domain R N U).
Local Notation C a := (@current_space R h2 N U hU a).
Local Notation M a := (@CurrentMass.value R h2 N a U hU).
Local Notation F a := (@is_flat_current R h2 N a U hU).
Local Notation Rep a := (@is_integration_representable_current R h2 N a U hU).
Local Notation mu a P hP := (@NormalisedCurrent.measure R h2 N a U hU P hP).
Local Notation Nm := (@current_normal_mass R h2 N U hU k.+1).
Variable T : C m.
Local Notation BT := (@current_boundary R h2 N d U hU T).
Variable K : smooth_compact_set (hNX N) U.
Hypotheses (hTK : @is_flat_current_supported_in R h2 N m U hU K T)
  (hBK : @is_flat_current_supported_in R h2 N d U hU K BT)
  (hTM : (M m T< +oo)%E) (hBM : (M d BT< +oo)%E)
  (hTRep : Rep m T) (hBRep : Rep d BT).
Let hTF : F m T := ex_intro _ K hTK.
Let hBF : F d BT := ex_intro _ K hBK.
Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R (XT N) (XT n) U f.
Variable L : R.
Hypothesis hL : @is_least_metric_lipschitz_constant R (XT N) (XT n) (smooth_compact_carrier K) f L.
Variable z : Y.
Local Notation Bz r := (@metric_closed_ball R [the metricType R of XT n] z r).
Local Notation E r := [set x : UT | Bz r (f (set_val x))].
Local Notation rad r := (euclidean_unit_ball_volume R n*r^+n).

(** Source for [slice_transverse_normal_mass_at]: bound the normal
    mass at a prescribed transverse level of Federer 4.3.11, p. 449,
    by the two ball-quotient estimates of 4.3.2(2), pp. 438–439. *)
Theorem slice_transverse_normal_mass_at (a r0 : R) (S : C k.+1) : 0<=a -> 0<r0 ->
  (forall r : R, 0<r -> r<r0 ->
    (mu m T hTRep (E r)+mu d BT hBRep (E r)<=(a*rad r)%:E)%E) ->
  @is_map_slice_at R h2 N n k.+1 U hU f hf T hTF z S ->
  (Nm S<=(L^+n*a+L^+n*a)%:E)%E.
Proof.
move=> ha hr0 hGrowth hAt.
have hMeasure q (P : C q) (hP : Rep q P) : is_measure (mu q P hP).
  exact: (distribution_representation_measure
    (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 N q U hU P hP))).
have hTd r (hr : 0<r) (hR : r<r0) : (mu m T hTRep (E r)<=(a*rad r)%:E)%E.
  apply: le_trans _ (hGrowth r hr hR).
  have h := leeD (lexx (mu m T hTRep (E r))) (measure_nonnegative (@hMeasure d BT hBRep) (E r)).
  by rewrite adde0 in h.
have hBd r (hr : 0<r) (hR : r<r0) : (mu d BT hBRep (E r)<=(a*rad r)%:E)%E.
  apply: le_trans _ (hGrowth r hr hR).
  have h := leeD (measure_nonnegative (@hMeasure m T hTRep) (E r)) (lexx (mu d BT hBRep (E r))).
  by rewrite add0e in h.
have hT := @slice_transverse_mass_at_level R h2 N n k.+1 U hU f hf K T hTK hTM hTRep
  L hL z a r0 S ha hr0 hTd hAt.
have [hBS eB] := @federer_4_3_1_slice_boundary R h2 N n U hU f hf k T hTF hBF z S hAt.
pose A := @map_slice R h2 N n k U hU f hf BT hBF z.
have hAtB : @is_map_slice_at R h2 N n k U hU f hf BT hBF z A.
  exact: (@eq_ind_r (C k) _ (fun Q=>@is_map_slice_at R h2 N n k U hU f hf BT hBF z Q)
    hBS A (map_slice_at_eq hBS)).
have hB := @slice_transverse_mass_at_level R h2 N n k U hU f hf K BT hBK hBM hBRep
  L hL z a r0 A ha hr0 hBd hAtB.
have hBfin := le_lt_trans hB (ltry _).
rewrite /current_normal_mass eB (@current_finite_mass_homogeneous R h2 N k U hU A _ hBfin)
  normrX normrN1 expr1n mul1e.
by rewrite EFinD; exact: leeD hT hB.
Qed.
End NormalMassAt.
