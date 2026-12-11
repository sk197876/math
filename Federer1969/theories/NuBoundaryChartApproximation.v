(** Federer (1969), 4.2.15, p. 413, and 4.2.26, pp. 428–429.
    Finite chart prefixes approximate the modular mass using
    the rectifiable lifts of the individual chart restrictions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet CurrentSpaces CurrentDomain
  CurrentSupportGeometry IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentAlgebra RectifiableCurrentApproximationUP
  RectifiableCurrentWitnesses IntegralCurrentUnionGroups TopologicalGroupUP
  SetSequenceDisjointification MeasureUP MeasureBasic MeasureSplit
  MeasureFiniteClosure TopologicalBorel RadonBorelRegularity
  BorelRegularMeasureUP
  MeasureFinitePrefixError FlatChainsModNuCongruence FlatChainsModNuMass
  FlatChainsModNuRepresentative FlatChainsModNuSliceLimit FlatChainsModNuSplit
  FlatChainsModNuSplitAlgebra FlatChainsModNuMeasurableSplits
  NuDeformationMassZero.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryChartApproximation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation UT := (current_domain R n Full).
Local Notation GIF := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu m).
Local Notation Vnu := (@nu_variation R h2 n Full hFull nu m).
Local Notation Cong := (@nu_congruent R h2 n Full hFull nu m).
Local Notation Split := (@nu_split_witness R h2 n Full hFull nu m).

(** Source for [nu_boundary_chart_remainder_mass]: the identities
    defining a split in Federer 4.2.26, p. 428, bound the mass
    of the residual by the variation outside the chart union,
    as in the final estimate of 4.2.15, p. 413. *)
Lemma nu_boundary_chart_remainder_mass (T W : C) (A : set UT) :
  GIF T -> (Mnu T < +oo)%E -> Split A T W ->
  (Mnu (T - W) <= Vnu T (~` A))%E.
Proof.
move=> hT hMT [hW [hMW [hSum [hNullW hNullR]]]].
have hR := nu_gif_sub hT hW.
have hMR := nu_mass_sub_finite hT hW hMT hMW.
have [hm [_ ht]] := nu_variation_total hR hMR.
rewrite -ht hSum hNullW add0e.
apply: le_trans (@measure_binary_cover R UT _ hm setT A (~` A) _) _.
  by move=> x _; case: (pselect (A x)); [left | right].
by rewrite hNullR add0e.
Qed.

Variable A : nat -> set UT.
Hypothesis hBorel : forall i, borel_set (A i).
Hypothesis hChart : forall i (W : C), GIF W -> (Mnu W < +oo)%E ->
  Vnu W (~` A i) = 0%E -> exists Q : C, Rect Q /\ Cong W Q.

(** Source for [nu_boundary_chart_prefix_lift]: the sum of chart
    currents in Federer 4.2.15, p. 413, with the modular split
    union property on p. 428. Split each successive chart out of
    the residual and retain a genuine rectifiable lift of its sum. *)
Lemma nu_boundary_chart_prefix_lift (T : C) :
  GIF T -> (Mnu T < +oo)%E ->
  forall N, exists W Q : C, [ /\ Split (set_sequence_prefix A N) T W,
    Rect Q & Cong W Q ].
Proof.
move=> hT hMT N; elim: N => [|N ih].
  have hEmpty : borel_set (set0 : set UT) := closed_borel_set closed0.
  have [W hW] := federer_4_2_26_borel_splits hEmpty hT hMT.
  have [hWI [hMW [_ [h0 _]]]] := hW.
  have [_ [_ hTot]] := nu_variation_total hWI hMW.
  rewrite setC0 hTot in h0.
  exists W, 0; split; first by rewrite set_sequence_prefix_zero.
    exists (smooth_compact_empty hNX Full); exact: rectifiable_current_zero.
  exact: nu_deformation_mass_zero_congruent hWI h0.
have [W [Q [hW hQ hCQ]]] := ih.
have [hWI [hMW _]] := hW.
have hR := nu_gif_sub hT hWI.
have hMR := nu_mass_sub_finite hT hWI hMT hMW.
have [Y hY] := federer_4_2_26_borel_splits (hBorel N) hR hMR.
have [hYI [hMY [_ [hNull _]]]] := hY.
have [Z [hZ hCZ]] := @hChart N Y hYI hMY hNull.
exists (W + Y), (Q + Z); split.
- rewrite set_sequence_prefix_succ.
  exact: federer_4_2_26_split_union hT hMT hW hY.
- exact: (subgroup_mul (@rectifiable_current_union_subgroup R h2 n m
    Full hFull) hQ hZ).
exact: nu_deformation_congruent_add hCQ hCZ.
Qed.

(** Source for [nu_boundary_chart_mass_approximation]: the
    mass approximation in Federer 4.2.15, p. 413, obtained here
    from the variation covered by the chart union and the
    identities for modular splits on pp. 428–429. *)
Theorem nu_boundary_chart_mass_approximation (T : C) :
  GIF T -> (Mnu T < +oo)%E -> Vnu T (~` \bigcup_i A i) = 0%E ->
  forall eps : R, 0 < eps -> exists Q : C,
    Rect Q /\ (Mnu (T - Q) < eps%:E)%E.
Proof.
move=> hT hMT hNull eps heps.
have [hm [hr ht]] := nu_variation_total hT hMT.
have hMeas i := borel_regular_borel_measurable hm (radon_borel_regular hm hr)
  (hBorel i).
have [N hN] : exists N,
    (Vnu T (setT `\` set_sequence_prefix A N) < eps%:E)%E.
  apply: (measure_finite_prefix_error hm (measure_measurable_whole hm)
    _ hMeas); first by rewrite ht.
  by rewrite setTD hNull lte_fin.
have [W [Q [hW hQ hC]]] := nu_boundary_chart_prefix_lift hT hMT N.
exists Q; split; first exact hQ.
have hTT := @nu_deformation_congruent_refl R h2 n Full hFull nu m T.
have hD := nu_congruent_sub hTT hC.
rewrite -(federer_4_2_26_mass_congruence hD).
rewrite setTD in hN.
exact: le_lt_trans (nu_boundary_chart_remainder_mass hT hMT hW) hN.
Qed.
End NuBoundaryChartApproximation.
