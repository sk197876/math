(** Federer (1969), 4.2.13, p. 410, modulo nu in 4.2.26, p. 431.
    The actual admissible projections of the ordinary approximants
    retain the exterior weighted modular-variation bound once the
    small-weight tails are controlled by the weighted convergence. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric CurrentDomain
  CurrentSpaces CurrentSupportGeometry IntegralCurrentClassesUP
  NormalisedCurrentSealed CurrentSlicesUP MeasureDensity
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  RadonMeasureUP MeasureAlmostUP ExtendedRealOrderLimit
  MeasureSubsetIntegral PartialFunctionBasic SummableRealFunctionUP
  EuclideanDistributionMeasureContext HausdorffMeasure AdmissibleDeformationUP
  AdmissibleDeformationPushforwardValue IntegralGeometricDeformationMap
  IntegralGeometricDeformationChoice CubicalRetraction
  CubicalRetractionIntegralWeight
  FlatChainsModNuMass DeformationTheoremTranslation
  NuDeformationTranslationIntegral NuDeformationWeightedConvergenceApprox
  NuDeformationWeightedConvergenceTail NuDeformationIntegralGeometricTranslation
  NuDeformationIntegralGeometricChartWeak NuDeformationIntegralGeometricCutLimit
  NuDeformationIntegralGeometricProjectionTail
  NuDeformationIntegralGeometricWeight
  NuDeformationIntegralGeometricTailTransport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricProjectionEventual.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j nu : nat.
Local Notation m := (j.+1).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation ET := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R ET m).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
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
Local Notation Phi := (fun x : ET => (integral_geometric_chart g eps x : ET)).
Local Notation v := (integral_geometric_weight g eps a m).
Local Notation F := (integral_geometric_retraction g gi eps a m).
Local Notation hv := (integral_geometric_weight_admissible hg heps a hmn).
Local Notation hf :=
  (integral_geometric_retraction_admissible hg hgi hgK hgiK heps a hmn).
Local Notation sigma := (@cubical_retraction R n m).
Local Notation u := (@cubical_retraction_weight R n m).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation img mu := (measure_pushforward Phi mu).
Variable T : nat -> C.
Hypothesis hAd : forall i, is_admissible_degree_current v (T i).
Local Notation hR i := ((hAd i).1.1.1).
Local Notation rho i := (@deformation_variation R h2 n m (T i) (hR i)).
Local Notation P i := (@admissible_degree_pushforward R h2 n n v hv F hf m
  (T i) (hAd i)).

(** Source for [nu_deformation_integral_geometric_projection_eventual]:
    the 4.2.13 exterior pushforward estimate, Federer p. 410, on
    the ordinary approximants used for 4.2.26, p. 431. Weighted
    convergence supplies uniform eventual tail bounds. *)
Theorem nu_deformation_integral_geometric_projection_eventual
    (J K : set XT) (hKe : K !=set0) (tau : set ET -> \bar R) e :
  (0 < nu)%N -> compact J -> closed K -> 0 < e ->
  H (sigma @` [set y | (exists2 x, K x & a + Phi x = y) /\ 0 < u y]) = 0%E ->
  (forall i, rect (T i)) -> (forall i, spt (T i) `<=` J) ->
  is_measure tau -> is_radon_measure tau -> (tau setT < +oo)%E ->
  measure_almost_everywhere tau J ->
  nu_deformation_compact_measure_limit (fun i => rho i) tau ->
  (W (img tau) m a < +oo)%E ->
  extended_order_limit (fun i => W (img (rho i)) m a) (W (img tau) m a) ->
  exists N, forall i, (N <= i)%N ->
    (Mnu (P i) <= (n%:R ^+ m)%:E * W (img (measure_restrict tau (~` K))) m a
      + e%:E)%E.
Proof.
move=> hNu hJ hK he hNull hRect hSupp hm hr ht hCarry hWeak hFin hWeighted.
have hn : (0 < n)%N := leq_ltn_trans (leq0n _) hmn.
have hnR : (0 : R) < n%:R by rewrite ltr0n.
have hC : continuous Phi := integral_geometric_chart_continuous hg heps.
have hP := integral_geometric_chart_proper hgi hgK hgiK heps.
have hRho i : is_measure (rho i) /\ is_radon_measure (rho i) :=
  deformation_variation_laws (hR i).
have [hmI [hrI _]] := nu_deformation_integral_geometric_chart_radon
  hg hgi hgK hgiK heps hm hr.
have hRR i : is_measure (img (rho i)) /\ is_radon_measure (img (rho i)).
  have [hM [hR' _]] := nu_deformation_integral_geometric_chart_radon
    hg hgi hgK hgiK heps (hRho i).1 (hRho i).2.
  by split.
have hChartWeak := @nu_deformation_integral_geometric_chart_weak R n
  Phi hC hP (fun i => rho i) tau hRho hm hr hWeak.
have hChartCarry := @nu_deformation_integral_geometric_chart_carried R ET ET
  Phi tau J hm hCarry.
have hJE : @compact ET J.
  have := @continuous_compact XT ET (fun x => x) J
    (@continuous_subspaceT XT ET J _
      (@euclidean_distribution_norm_to_inner R n)) hJ.
  by rewrite image_id.
have hJI : compact (Phi @` J).
  exact: (@continuous_compact ET ET Phi J
    (@continuous_subspaceT ET ET J Phi hC) hJE).
pose c : R := n%:R ^+ m.
have hc : 0 < c by rewrite /c exprn_gt0.
have he2 : 0 < e / 2 by rewrite divr_gt0.
have hc2 : 0 < (e / 2) / c by rewrite divr_gt0.
have [d [hd [N1 hN1]]] := @nu_deformation_small_weight_tails_eventually
  R n (Phi @` J) hJI (fun i => img (rho i)) (img tau) m a hRR hmI hrI
  hChartCarry hChartWeak hFin hWeighted _ hc2.
pose r := d / n%:R.
have hr0 : 0 < r by rewrite /r divr_gt0.
have hdE : n%:R * r = d by rewrite /r mulrC divfK // gt_eqF.
have hE tail : (tail <= (e / 2 / c)%:E)%E ->
    (c%:E * tail <= (e / 2)%:E)%E.
  move=> ht0.
  have hcE : (0 <= c%:E)%E by rewrite lee_fin; exact: ltW hc.
  apply: le_trans (lee_wpmul2l hcE ht0) _.
  by rewrite -EFinM lee_fin mulrC divfK // gt_eqF.
have [N2 hN2] := @nu_deformation_integral_geometric_projection_cut_limit
  R h2 n j nu g gi hg hgi hgK hgiK eps heps a hmn J K hKe r T hAd
  tau (e / 2) hNu hJ hK hr0 he2 hNull hRect hSupp hm hr hWeak.
have hExt := @nu_deformation_integral_geometric_clipped_exterior_bound
  R n g gi hg hgi hgK hgiK eps heps a m m tau K r hn (leqnn m) hr0 hm hr ht hK.
exists (maxn N1 N2)=> i hi.
have hCut := hN2 i (leq_trans (leq_maxr _ _) hi).
have hTail := @nu_deformation_integral_geometric_tail_transport R h2 n m
  g hg eps heps a hmn (T i) (hR i) r.
have hSmall := hN1 i (leq_trans (leq_maxl _ _) hi)
  [set y : ET | u (a + y) <= n%:R * r] (ltac:(by rewrite hdE)).
have hBound := @nu_deformation_integral_geometric_projection_mass
  R h2 n m v hv F hf (T i) (hAd i) nu r hr0 (hRect i).
apply: le_trans hBound _.
have hQT := le_trans hCut (leeD hExt (lexx ((e / 2)%:E))).
have hTT := le_trans hTail (hE _ hSmall).
apply: le_trans (leeD hQT hTT) _.
rewrite -addeA -EFinD.
by have -> : e / 2 + e / 2 = e by rewrite -splitr.
Qed.
End NuGeometricProjectionEventual.
