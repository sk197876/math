(** Federer (1969), 4.2.26, p. 431, (4.2.14)^nu. The cycle argument
    of 4.2.14, p. 411, uses the distance sublevel cuts, the modular
    version of the 4.2.13 projection estimate, and continuity from
    above of the actual modular variation. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric CurrentDomain
  CurrentSpaces CurrentBoundary CurrentSupportGeometry SmoothCompactSet
  SmoothCompactNeighbourhoods FiniteCoordinates IsotropyGroupTopology
  MetricSetDistanceUP MetricSetDistanceSealed MetricSetDistanceBasic
  MetricSetDistanceClosure IntegralCurrentClassesUP IntegralCurrentAlgebra
  IntegralCurrentMonotone IntegralGeometricMeasure
  IntegralGeometricNullVariationCycle BoundaryRectifiabilityBallCover
  ArchimedeanReciprocal LebesgueScalarMeasure MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasureContinuityAbove FlatChainsModNuSplit FlatChainsModNuSize
  FlatChainsModNuCongruence FlatChainsModNuMass FlatChainsModNuMassApprox
  FlatChainsModNuInterior FlatChainsModNuVariationNegate
  FlatChainsModNuSublevelSplit FlatChainsModNuSublevelSplits
  FlatChainsModNuSplitDifference FlatChainsModNuSplitLimit
  FlatChainsModNuSliceMassIntegral
  NuDeformationMassZero NuDeformationIntegralGeometricCuts
  NuDeformationIntegralGeometricReduction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricCycles.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation gif d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation gifIn J d :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull d J).
Local Notation Mnu d := (@nu_mass R h2 n Full hFull nu d).
Local Notation VV d := (@nu_variation R h2 n Full hFull nu d).
Local Notation Fnu J d := (@nu_flat_size R h2 n Full hFull J nu d).
Local Notation bd d := (@current_boundary R h2 n d Full hFull).
Local Notation spt d := (@current_support R h2 n Full hFull d).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation pre K := ([set x : UT | K (set_val x)]).
Local Notation sub u r := ([set x : UT | u (set_val x) <= r]).
Local Notation Int J := (norm_domain_interior NX (smooth_compact_carrier J)).
Local Notation IG d hmn := (@integral_geometric_measure R n d hmn 1%E).
Local Notation splitW d A := (@nu_split_witness R h2 n Full hFull nu d A).

(** Source for [nu_deformation_integral_geometric_projection_claim]:
    the 4.2.13 projection estimate used for modular cycles in
    Federer 4.2.26, p. 431, after the scale eps tends to zero as in
    4.2.14, p. 411. The comparison index is common to the sublevel
    representatives in a fixed source compact set. *)
Definition nu_deformation_integral_geometric_projection_claim j : Prop :=
  forall (hmn : (j.+1 < n)%N) (D : Index) (K : set XT),
    (0 < nu)%N -> compact K -> IG j.+1 (ltnW hmn) K = 0%E ->
    exists (J : Index) (c : R), 0 <= c /\
      smooth_compact_carrier D `<=` Int J /\
      forall S : C j.+1, gifIn D j.+1 S -> (Mnu j.+1 S < +oo)%E ->
        (Mnu j (bd j S) < +oo)%E ->
        (Fnu J j.+1 S <= c%:E * VV j.+1 S (~` pre K))%E.

(** Source for [nu_deformation_integral_geometric_cycle_of_projection]:
    the modular form of the second proof of Federer 4.2.14, p. 411,
    used in 4.2.26, p. 431. Each sublevel split witness has finite
    modular boundary mass for almost every radius, by p. 429. Its
    modular variation outside K and its difference from the zero
    sublevel split witness are controlled by the same annular mass. *)
Theorem nu_deformation_integral_geometric_cycle_of_projection j :
  nu_deformation_integral_geometric_projection_claim j ->
  @nu_deformation_integral_geometric_compact_cycle_claim R h2 n nu j.
Proof.
move=> hProj hmn T K hNu hT hMT hBT hK hK0.
have [hm [hr ht]] := nu_variation_total hT hMT.
case: (pselect (K !=set0))=> [hKe|hKe].
  pose u := @MetricSetDistance.value R XT K hKe.
  have hd := @MetricSetDistance.laws R XT K hKe.
  have hu := @integral_geometric_null_distance_lipschitz R n K hKe.
  have hKc : closed K := compact_closed (@metric_hausdorff R XT) hK.
  have h0 : sub u 0%R = pre K.
    apply/seteqP; split=> x /=.
    - move=> hx; apply: hKc.
      apply: (metric_set_distance_zero_closure hd _).1.
      apply/eqP; by rewrite eq_le hx (metric_set_distance_nonnegative hd).
    move=> hx; change (u (set_val x) <= 0).
    by rewrite /u (metric_set_distance_member hd hx).
  have ho r : open (~` sub u r).
    rewrite (_ : ~` sub u r = [set z : UT | r < u (set_val z)]).
      exact: (nu_level_open Full hu r).2.
    by apply/seteqP; split=> x /=; rewrite ltNge; move/negP.
  have [D0 hD0] := nu_sublevel_splits_in hT hMT.
  have [S0 [hS0D hS0]] := hD0 u hu 0.
  have [D1 hD1] := hT.
  pose D2 := smooth_compact_union D0 D1.
  have [I hDI] := @smooth_compact_neighbourhood_exists R X NX hNX n
    (@coordinate_basis R n) (@coordinate_basisP R n) Full hFull D2.
  have [D hID] := @smooth_compact_neighbourhood_exists R X NX hNX n
    (@coordinate_basis R n) (@coordinate_basisP R n) Full hFull I.
  have h0D : smooth_compact_carrier D0 `<=` smooth_compact_carrier D.
    move=> x hx; apply: (norm_domain_interior_member hNX); apply: hID.
    apply: (norm_domain_interior_member hNX); apply: hDI.
    by left.
  have hS0D' := integral_flat_current_compact_monotone h0D hS0D.
  have hTI : spt j.+1 T `<=` Int I.
    move=> x hx; apply: hDI; right.
    exact: (@nu_flat_support_in R h2 n Full hFull D1 j.+1 T hD1 x hx).
  have [J [c [hc [hDJ hF]]]] := hProj hmn D K hNu hK hK0.
  have [b0 hb0] := @nu_lipschitz_compact_bound R n Full u hu I.
  pose b := `|b0| + 1.
  have hb : 0 < b.
    have hb0pos := normr_ge0 b0.
    rewrite /b; lra.
  have hab x : smooth_compact_carrier I x -> -b < u x < b.
    move=> hx; have hx' := le_trans (hb0 x hx) (ler_norm b0).
    have hL := ler_norm (- u x); rewrite normrN in hL.
    have hU := ler_norm (u x).
    apply/andP; by split; rewrite /b; lra.
  have hAB : -b < b by lra.
  have hae := nu_deformation_integral_geometric_normal_cuts hu hID hT hMT
    hBT hTI hab hAB.
  have hae' := (measure_almost_everywhere_on_implication L1 _ _).1 hae.
  have hS0DJ : spt j.+1 S0 `<=` Int J.
    move=> x hx; apply: hDJ.
    exact: (@nu_flat_support_in R h2 n Full hFull D j.+1 S0 hS0D' x hx).
  have hF0 : Fnu J j.+1 S0 = 0%E.
    apply: nu_ereal_small_zero; first exact: nu_flat_size_nonnegative.
    move=> e he.
    pose F k := sub u k.+1%:R^-1 `\` sub u 0%R.
    have hFm k : measure_measurable (VV j.+1 T) (F k).
      apply: (measure_measurable_difference hm).
      - exact: nu_radon_closed_measurable hr (ho _).
      exact: nu_radon_closed_measurable hr (ho _).
    have hFdec k l : (k <= l)%N -> F l `<=` F k.
      move=> hkl x [h1 h2']; split=> //.
      apply: le_trans h1 _.
      by rewrite lef_pV2 ?posrE ?ltr0Sn // ler_nat ltnS.
    have hFini : (VV j.+1 T (F 0%N) < +oo)%E.
      by apply: le_lt_trans (measure_mono hm (subsetT _)) _; rewrite ht.
    have [_ [_ hLim]] := measure_continuity_above hm hFm hFdec hFini.
    have hCap : \bigcap_k F k = set0.
      apply/seteqP; split; last exact: sub0set.
      move=> x hx; apply: (hx 0%N Logic.I).2.
      change (u (set_val x) <= 0); rewrite leNgt; apply/negP=> hPos.
      have [k hk] := real_reciprocal_below hPos.
      have hk' : u (set_val x) <= k.+1%:R^-1 := (hx k Logic.I).1.
      by move: hk'; rewrite leNgt hk.
    rewrite hCap (measure_empty hm) in hLim.
    have hec : 0 < e / (c + 1) by rewrite divr_gt0 //; lra.
    have hecE : (0 < (e / (c + 1))%:E)%E by rewrite lte_fin.
    have [N hN] := hLim _ hecE.
    have hR : 0 < Num.min b N.+1%:R^-1.
      by rewrite lt_min hb invr_gt0 ltr0Sn.
    have [r [/andP [hr0 hrU] hGood]] := ae_exists_below hae' hR.
    have /andP [hrb hrN] : (r < b) && (r < N.+1%:R^-1).
      by move: hrU; rewrite lt_min.
    have hri : r \in `]-b, b[ by rewrite in_itv /= hrb; lra.
    have [S [hSD [hSW hMB]]] := hGood hri.
    have hSt : sub u 0%R `<=` sub u r.
      by move=> x hx; exact: le_trans hx (ltW hr0).
    have hSub : sub u r `\` sub u 0%R `<=` F N.
      by move=> x [hx hn]; split=> //; exact: le_trans hx (ltW hrN).
    have hBand := le_lt_trans (measure_mono hm hSub) (hN N (leqnn N)).
    have hSM := hSW.2.1.
    have hSG := hSW.1.
    have [hmS [hrS _]] := nu_variation_total hSG hSM.
    have hOutside : (VV j.+1 S (~` pre K) <=
        VV j.+1 T (sub u r `\` sub u 0%R))%E.
      rewrite -h0 (nu_radon_closed_measurable hrS (ho r) (~` sub u 0%R)).
      have hSubComplement : (~` sub u 0%R) `\` sub u r `<=` ~` sub u r.
        by move=> x [].
      rewrite (measure_null_subset hmS hSubComplement hSW.2.2.2.1) adde0.
      rewrite setIC -setDE.
      exact: (nu_split_witness_le hT hMT hSW _).1.
    have hDiff := nu_split_difference_mass hT hMT (ho r) (ho 0) hSt hSW hS0.
    have hDiff' : (Mnu j.+1 (S0 - S) <=
        VV j.+1 T (sub u r `\` sub u 0%R))%E.
      by rewrite -opprB nu_mass_negate.
    have hS0SD := integral_flat_current_subtract_supported hS0D' hSD.
    have hDS : spt j.+1 (S0 - S) `<=` Int J.
      move=> x hx; apply: hDJ.
      exact: (@nu_flat_support_in R h2 n Full hFull D j.+1 _ hS0SD x hx).
    have hSFS := @federer_4_2_26_mass_flat_le R h2 n Full hFull nu J j.+1
      (S0 - S) (ex_intro _ D hS0SD) hDS.
    have eS0 : S0 = (S0 - S) + S by rewrite subrK.
    rewrite eS0.
    apply: le_trans (@nu_flat_size_add_any R h2 n Full hFull nu J j.+1 _ _) _.
    apply: le_trans (leeD (le_trans hSFS hDiff') (hF S hSD hSM hMB)) _.
    have hcE : (0 <= c%:E)%E by rewrite lee_fin.
    apply: le_trans (leeD (ltW hBand)
      (lee_wpmul2l hcE (le_trans hOutside (ltW hBand)))) _.
    rewrite -EFinM -EFinD lee_fin.
    have hc1 : 0 < c + 1 by lra.
    have eB : e / (c + 1) + c * (e / (c + 1)) =
        (e / (c + 1)) * (c + 1) by ring.
    by rewrite eB divfK // gt_eqF.
  have hS0C : @nu_congruent R h2 n Full hFull nu j.+1 S0 0.
    by exists J; rewrite subr0.
  have hZ : Mnu j.+1 S0 = 0%E.
    by rewrite (federer_4_2_26_mass_congruence hS0C) nu_deformation_zero_mass.
  have [hm0 [hr0 ht0]] := nu_variation_total hS0.1 hS0.2.1.
  have e0 : VV j.+1 S0 (pre K) = 0%E.
    have hVoid : VV j.+1 S0 setT = 0%E by rewrite ht0.
    exact: (measure_null_subset hm0 (subsetT (pre K)) hVoid).
  by rewrite -h0 (hS0.2.2.1 (sub u 0%R)) hS0.2.2.2.2 adde0 h0 e0.
have -> : pre K = set0.
  apply/seteqP; split; last exact: sub0set.
  by move=> x hx; apply: hKe; exists (set_val x).
exact: measure_empty.
Qed.
End NuGeometricCycles.
