(** Federer (1969), 4.2.13, p. 410, modulo nu in 4.2.26, p. 431.
    For a fixed positive cutoff, the modular masses of the images of
    the ordinary approximants are eventually bounded by the limiting
    exterior weighted variation, with an arbitrarily small error. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology num_normedtype lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric CurrentDomain
  CurrentSpaces CurrentSupportGeometry IntegralCurrentClassesUP
  NormalisedCurrentSealed
  MetricSetDistanceUP MetricSetDistanceSealed MetricSetDistanceBasic
  MetricSetDistanceContinuity EuclideanDistributionMeasureContext
  MeasureUP MeasureBasic MeasureDensity RadonMeasureUP ExtendedRealOrderLimit
  ContinuousRadonDensity
  IsotropyGroupTopology RealOpenIntervals SummableRealFunctionUP
  HausdorffMeasure AdmissibleDeformationUP AdmissibleDeformationImage
  CurrentSlicesUP IntegralGeometricDeformationMap CubicalRetraction
  FlatChainsModNuMass DeformationTheoremTranslation
  NuDeformationWeightedConvergenceApprox NuDeformationRectifiableImageCutoffs
  NuDeformationIntegralGeometricCutoffTube
  NuDeformationIntegralGeometricCutWeight
  NuDeformationIntegralGeometricProjectionCut
  NuDeformationIntegralGeometricWeightedClosed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricCutLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j nu : nat.
Local Notation m := (j.+1).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ET := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R ET m).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu m).
Variables g gi : Hom X X.
Hypothesis hg : forall x, NX (g x) = NX x.
Hypothesis hgi : forall x, NX (gi x) = NX x.
Hypotheses (hgK : cancel g gi) (hgiK : cancel gi g).
Variable eps : R.
Hypothesis heps : 0 < eps.
Variable a : X.
Hypothesis hmn : (m < n)%N.
Local Notation Phi := (integral_geometric_chart g eps).
Local Notation v := (integral_geometric_weight g eps a m).
Local Notation F := (integral_geometric_retraction g gi eps a m).
Local Notation hv := (integral_geometric_weight_admissible hg heps a hmn).
Local Notation hf :=
  (integral_geometric_retraction_admissible hg hgi hgK hgiK heps a hmn).
Local Notation Im := (@admissible_image R h2 n n v hv F hf m).
Local Notation sigma := (@cubical_retraction R n m).
Local Notation u := (@cubical_retraction_weight R n m).
Variables W K : set XT.
Hypothesis hKe : K !=set0.
Variable r : R.
Local Notation d := (@MetricSetDistance.value R XT K hKe).
Local Notation hd := (@MetricSetDistance.laws R XT K hKe).
Local Notation pre B := ([set x : UT | B (set_val x)]).
Local Notation sup := (@current_slice_strict_superlevel R n Full v r).
Local Notation w :=
  (@nu_deformation_integral_geometric_clipped_weight R n v r m).
Local Notation density mu := (measure_with_density mu (real_total_integrand w)).
Variable T : nat -> C.
Hypothesis hAd : forall i, is_admissible_degree_current v (T i).
Local Notation hR i := ((hAd i).1.1.1).
Local Notation mu i :=
  (@NormalisedCurrent.measure R h2 n m Full hFull (T i) (hR i)).
Local Notation rho i := (@deformation_variation R h2 n m (T i) (hR i)).
Local Notation Tr i := (@nu_admissible_rectifiable_cutoff R h2 n m v hv
  (T i) (hR i) r).
Local Notation psi i := (measure_with_density (mu i)
  (real_total_integrand
    (fun z : UT => admissible_weight_power v m (set_val z)))).

(** Source for [nu_deformation_integral_geometric_projection_cut_limit]:
    fixed-cutoff analogue of the weighted pushforward estimate in
    Federer 4.2.13, p. 410. Use the actual modular and ordinary
    variation measures from 4.2.26, p. 427 and 4.1.7, p. 358. *)
Theorem nu_deformation_integral_geometric_projection_cut_limit
    (tau : set ET -> \bar R) e :
  (0 < nu)%N -> compact W -> closed K -> 0 < r -> 0 < e ->
  H (sigma @` [set y | (exists2 x, K x & a + Phi x = y) /\ 0 < u y]) = 0%E ->
  (forall i, rect (T i)) -> (forall i, spt (T i) `<=` W) ->
  is_measure tau -> is_radon_measure tau ->
  nu_deformation_compact_measure_limit (fun i => rho i) tau ->
  exists N, forall i, (N <= i)%N ->
    (Mnu (Im (Tr i)) <= density tau (~` K) + e%:E)%E.
Proof.
move=> hNu hW hK hr he hNull hRect hSupp hm hrTau hWeak.
have hvC : continuous (v : ET -> real_line_metric R).
  move=> x.
  exact (@continuous_comp ET XT (real_line_metric R) (fun y => y) v x
    (@euclidean_distribution_inner_to_norm R n x)
    (@admissible_weight_continuous R n v hv x)).
have [hw [hPos hOn]] :=
  @nu_deformation_integral_geometric_clipped_weight_laws R n v hvC r hr m.
have hEta := measure_with_density_is_measure hm
  (continuous_radon_density_nonnegative hm hPos).
have [hComp hLim] :=
  @nu_deformation_integral_geometric_cutoff_tube_images R n j g gi
    hg hgi hgK hgiK eps heps a hmn W K hKe r hW hK hr hNull.
pose c : R := nu%:R / 2.
have hc : 0 < c by rewrite /c divr_gt0 ?ltr0n.
have he2 : 0 < e / 2 by rewrite divr_gt0.
pose b := (e / 2) / c.
have hb : 0 < b by rewrite /b divr_gt0.
have [k hk] := hLim.2.2 b%:E (ltac:(by rewrite lte_fin)).
pose B := [set x : XT | d x <= k.+1%:R^-1].
pose D := W `&` [set x : XT | r <= v x] `&` B.
pose A := W `&` [set x : ET | k.+1%:R^-1 <= d x].
have hdC := metric_set_distance_continuous hd.
have hB : closed B :=
  ((@continuous_closedP XT (real_line_metric R) _).1 hdC _
    (@closed_le R k.+1%:R^-1)).
have hWid : @compact ET W.
  have := @continuous_compact XT ET (fun x => x) W
    (@continuous_subspaceT XT ET W _
      (@euclidean_distribution_norm_to_inner R n)) hW.
  by rewrite image_id.
have hA : @compact ET A.
  apply: compact_closedI hWid _.
  have hdE : continuous (d : ET -> real_line_metric R).
    move=> x.
    exact (@continuous_comp ET XT (real_line_metric R) (fun y => y) d x
      (@euclidean_distribution_inner_to_norm R n x) (@hdC x)).
  exact: ((@continuous_closedP ET (real_line_metric R) d).1 hdE _
    (@closed_ge R k.+1%:R^-1)).
have hAK : A `<=` (~` K).
  move=> x [_ hx] hKx.
  have hp : (0 : R) < k.+1%:R^-1 by rewrite invr_gt0 ltr0Sn.
  have eD : d x = 0 := metric_set_distance_member hd hKx.
  change (is_true (k.+1%:R^-1 <= d x)) in hx.
  by move: hx; rewrite eD leNgt hp.
have hRho i : is_measure (rho i) /\ is_radon_measure (rho i) :=
  deformation_variation_laws (hR i).
have hDensity i : is_radon_measure (density (rho i)).
  exact: (@nu_deformation_integral_geometric_clipped_weight_radon R n v hvC
    r hr m (rho i) (hRho i).1 (hRho i).2).
have hDtau : is_radon_measure (density tau).
  exact: (@nu_deformation_integral_geometric_clipped_weight_radon R n v hvC
    r hr m tau hm hrTau).
have [N hN] := nu_deformation_integral_geometric_weighted_closed hw hPos
  hRho hm hrTau hDensity hDtau hWeak hA he2.
exists N=> i hi.
have hDW : D `<=` admissible_domain v.
  by move=> x [[_ hx] _]; exact: lt_le_trans hr hx.
have hTD : (spt (T i) `&` [set x : XT | r <= v x] `&` B) `<=` D.
  by move=> x [[hx hvx] hbX]; split=> //; split=> //; exact: hSupp i x hx.
have hIm : @closed XT (F @` D) :=
  compact_closed (@metric_hausdorff R XT) (hComp k).
have hM := @nu_deformation_integral_geometric_projection_cut_mass R h2 n m
  nu v hv F hf (T i) (hAd i) B D r hNu (hRect i) hr hB hTD hDW hIm.
have hC1 : (c%:E * H (F @` D) <= (e / 2)%:E)%E.
  have hcE : (0 <= c%:E)%E by rewrite lee_fin; exact: ltW hc.
  apply: le_trans (lee_wpmul2l hcE (ltW (hk k (leqnn k)))) _.
  rewrite -EFinM lee_fin /b mulrC divfK //.
  by rewrite gt_eqF.
have hC2 : (psi i (sup `&` ~` pre B) <= density (rho i) A)%E.
  apply: (@nu_deformation_integral_geometric_cut_weight_bound R h2 n m
    (T i) (hR i) _ A _ w (compact_closed (@metric_hausdorff R ET) hA) hw hPos).
  - move=> z [hz _]; symmetry; exact: (hOn _ (ltW hz)).
  move=> z [_ hz] hs; split; first exact: hSupp i _ hs.
  have hz0 : ~ (d (set_val z) <= k.+1%:R^-1) := hz.
  have hz1 : k.+1%:R^-1 < d (set_val z).
    by rewrite ltNge; apply/negP.
  exact: ltW hz1.
apply: le_trans hM _.
apply: le_trans (leeD hC1 (le_trans hC2 (hN i hi))) _.
apply: le_trans (leeD (lexx _) (leeD (measure_mono hEta hAK) (lexx _))) _.
rewrite addeCA -EFinD.
by have -> : e / 2 + e / 2 = e by rewrite -splitr.
Qed.
End NuGeometricCutLimit.
