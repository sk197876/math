(** Federer (1969), 4.2.13, p. 410, modulo nu in 4.2.26, p. 431.
    The two ordinary variation sequences have a common weighted
    subsequence after the orthogonal-similarity chart. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric CurrentSpaces
  CurrentBoundary CurrentBoundarySupport CurrentSupportGeometry
  CurrentMassSealed NormalCurrentsUP
  SmoothCompactSet IntegralCurrentClassesUP IntegralCurrentInclusions
  NormalisedCurrentSealed FlatChainsModNuSplit FlatChainsModNuCongruence
  FlatChainsModNuMass FlatChainsModNuBoundaryApprox
  MeasureAlmostUP MeasureUP MeasureBasic MeasurePushforward RadonMeasureUP
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  DeformationTheoremTranslation CubicalRetractionSymmetry
  IntegralGeometricDeformationMap IntegralGeometricDeformationChoice
  ExtendedRealOrderLimit NuDeformationTranslationIntegral
  NuDeformationTranslationVariation NuDeformationWeightedConvergenceCurrent
  NuDeformationWeightedConvergencePair NuDeformationWeightedConvergenceApprox
  NuDeformationPairedTranslationAdmissible
  NuDeformationIntegralGeometricTranslation
  NuDeformationIntegralGeometricChartWeak.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricPairedLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ET := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation gif p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation Vnu p := (@nu_deformation_variation R h2 n nu p).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation cube := (@cubical_unit_cube R n).
Variables g gi : Hom X X.
Hypothesis hg : forall x, NX (g x) = NX x.
Hypothesis hgi : forall x, NX (gi x) = NX x.
Hypotheses (hgK : cancel g gi) (hgiK : cancel gi g).
Variable eps : R.
Hypothesis heps : 0 < eps.
Local Notation Phi := (fun x : ET => (integral_geometric_chart g eps x : ET)).
Local Notation img mu := (measure_pushforward Phi mu).
Local Notation W := (@nu_deformation_weighted_integral R n).
Variable J : smooth_compact_set hNX Full.
Local Notation carrier := (smooth_compact_carrier J).
Local Notation Int := (norm_domain_interior NX carrier).
Variable j : nat.
Local Notation m := (j.+1).
Variable T : C m.
Hypothesis hT : gif m T.
Hypothesis hTJ : spt m T `<=` Int.
Variables (Rs : nat -> C m) (Qs : nat -> C j).
Hypothesis hR : @nu_approximating_sequence R h2 n Full hFull nu J m T Rs.
Hypothesis hQ : @nu_approximating_sequence R h2 n Full hFull nu J j (bd j T) Qs.
Local Notation repR i := ((integral_current_normal_supported (hR.1 i%N)).1.1.1).
Local Notation repQ i := ((integral_current_normal_supported (hQ.1 i%N)).1.1.1).
Local Notation rho i := (@deformation_variation R h2 n m (Rs i) (repR i)).
Local Notation sigma i := (@deformation_variation R h2 n j (Qs i) (repQ i)).
Local Notation mu := (Vnu m T).
Local Notation gamma := (Vnu j (bd j T)).

(** Source for [nu_deformation_integral_geometric_paired_almost]:
    the paired approximants of Federer 4.2.26, p. 429, give the
    common weighted subsequence required on p. 431, with the
    rotated chart of 4.2.13, p. 410. *)
Lemma nu_deformation_integral_geometric_paired_almost :
  (j < n)%N -> (Mnu m T < +oo)%E -> (Mnu j (bd j T) < +oo)%E ->
  measure_almost_everywhere_on Leb cube [set a |
    (W (img mu) m a < +oo)%E /\ (W (img gamma) j a < +oo)%E /\
    exists phi : nat -> nat,
      (forall i, (phi i < phi i.+1)%N) /\
      (forall i, (W (img (rho (phi i))) m a < +oo)%E /\
        (W (img (sigma (phi i))) j a < +oo)%E) /\
      extended_order_limit (fun i => W (img (rho (phi i))) m a)
        (W (img mu) m a) /\
      extended_order_limit (fun i => W (img (sigma (phi i))) j a)
        (W (img gamma) j a)].
Proof.
move=> hj hMT hMB.
have hBd := nu_global_boundary_integral_flat hT.
have hBJ : spt j (bd j T) `<=` Int.
  move=> x hx; apply: hTJ; exact: current_boundary_support_subset hx.
have hJE : @compact ET carrier.
  have := @continuous_compact XT ET (fun x => x) carrier
    (@continuous_subspaceT XT ET carrier _
      (@euclidean_distribution_norm_to_inner R n))
    (smooth_compact_is_compact J).
  by rewrite image_id.
have hC : continuous Phi := integral_geometric_chart_continuous hg heps.
have hP := integral_geometric_chart_proper hgi hgK hgiK heps.
have hKc : @compact ET (Phi @` carrier) :=
  @continuous_compact ET ET Phi carrier
    (@continuous_subspaceT ET ET carrier Phi hC) hJE.
have hM p A : gif p A -> (Mnu p A < +oo)%E ->
  is_measure (Vnu p A) /\ is_radon_measure (Vnu p A) /\
  ((Vnu p A) setT < +oo)%E.
  move=> hA hF; have [hm [hr ht]] := nu_deformation_variation_laws hA hF.
  by split=> //; split=> //; rewrite ht.
have hL (tau : set ET -> \bar R) :
  is_measure tau /\ is_radon_measure tau /\ (tau setT < +oo)%E ->
  is_measure (img tau) /\ is_radon_measure (img tau) /\
  ((img tau) setT < +oo)%E.
  move=> [hm [hr ht]].
  have [hm' [hr' eTot]] := nu_deformation_integral_geometric_chart_radon
    hg hgi hgK hgiK heps hm hr.
  by split=> //; split=> //; rewrite eTot.
have hLrho i : is_measure (rho i) /\ is_radon_measure (rho i) /\
    (rho i setT < +oo)%E.
  by have [hm hr _ hFin] := nu_deformation_integral_variation_laws (hR.1 i).
have hLsig i : is_measure (sigma i) /\ is_radon_measure (sigma i) /\
    (sigma i setT < +oo)%E.
  by have [hm hr _ hFin] := nu_deformation_integral_variation_laws (hQ.1 i).
have hLmu := hM m T hT hMT.
have hLgam := hM j (bd j T) hBd hMB.
have hR' i := hL _ (hLrho i).
have hQ' i := hL _ (hLsig i).
have hMu' := hL _ hLmu.
have hGam' := hL _ hLgam.
have hCarryMu := @nu_deformation_integral_geometric_chart_carried R ET ET
  Phi mu carrier hLmu.1
  (@nu_deformation_variation_carried R h2 n nu m J T Rs
    (fun i => repR i) hT hTJ hR hMT).
have hCarryGam := @nu_deformation_integral_geometric_chart_carried R ET ET
  Phi gamma carrier hLgam.1
  (@nu_deformation_variation_carried R h2 n nu j J (bd j T) Qs
    (fun i => repQ i) hBd hBJ hQ hMB).
have hWR := @nu_deformation_integral_geometric_chart_weak R n Phi hC hP
  (fun i => rho i) mu (fun i => conj (hLrho i).1 (hLrho i).2.1)
  hLmu.1 hLmu.2.1 (@nu_deformation_ordinary_variations_weak_limit
    R h2 n nu m J T Rs (fun i => repR i) hT hTJ hR hMT).
have hWQ := @nu_deformation_integral_geometric_chart_weak R n Phi hC hP
  (fun i => sigma i) gamma (fun i => conj (hLsig i).1 (hLsig i).2.1)
  hLgam.1 hLgam.2.1 (@nu_deformation_ordinary_variations_weak_limit
    R h2 n nu j J (bd j T) Qs (fun i => repQ i) hBd hBJ hQ hMB).
apply: (@nu_deformation_weighted_pair_almost R n (Phi @` carrier) hKc
  (fun i => img (rho i)) (fun i => img (sigma i)) (img mu) (img gamma) m j
  hj (leq_trans (leqnSn _) hj) hR' hQ' hMu'.1 hMu'.2.1 hMu'.2.2
  hGam'.1 hGam'.2.1 hGam'.2.2 hCarryMu hCarryGam hWR hWQ).
- rewrite /measure_pushforward !preimage_setT.
  exact: (@nu_deformation_ordinary_variations_total_limit R h2 n nu m J T
    Rs (fun i => repR i) hT hR hMT).
rewrite /measure_pushforward !preimage_setT.
exact: (@nu_deformation_ordinary_variations_total_limit R h2 n nu j J (bd j T)
  Qs (fun i => repQ i) hBd hQ hMB).
Qed.
End NuGeometricPairedLimit.
