(** Federer (1969), 4.2.26, pp. 426–427 and 431.
    Turn the simultaneous convergence of the two weights
    into uniform estimates on the small cubical sublevels. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct
  EuclideanDistributionMeasureContext SmoothCompactSet
  CurrentSpaces CurrentSupportGeometry CurrentIntegrationCriterion
  CurrentMassSealed
  IntegralCurrentClassesUP IntegralCurrentInclusions
  MeasureSubsetIntegral PartialFunctionUP PartialFunctionBasic
  ExtendedRealOrderLimit
  CubicalRetraction CubicalRetractionIntegralWeight
  DeformationTheoremTranslation
  FlatChainsModNuMass FlatChainsModNuBoundaryApprox
  NuDeformationTranslationIntegral NuDeformationTranslationVariation
  NuDeformationWeightedConvergenceApprox NuDeformationWeightedConvergenceCurrent
  NuDeformationWeightedConvergenceTail.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitTailAdapter.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu p : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation CT := (@current_space R h2 n Full hFull p).
Local Notation spt := (@current_support R h2 n Full hFull p).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu p).
Local Notation W := (@nu_deformation_weighted_integral R n).
Variable K : smooth_compact_set hNX Full.
Variable T : CT.
Variable Y : nat -> CT.
Hypothesis hY : @nu_approximating_sequence R h2 n Full hFull nu K p T Y.
Hypothesis hT : @is_integral_flat_current R h2 n Full hFull p T.
Hypothesis hTK : forall x, spt T x ->
  norm_domain_interior NX (smooth_compact_carrier K) x.
Hypothesis hM : (Mnu T < +oo)%E.
Local Notation hR i := (integral_current_normal_supported (hY.1 i)).1.1.1.
Local Notation rho i := (@deformation_variation R h2 n p (Y (i)%N) (hR (i)%N)).
Local Notation mu := (@nu_deformation_variation R h2 n nu p T).
Variable a : E.
Variable phi : nat -> nat.
Hypothesis hPhi : forall i, (i <= phi i)%N.
Hypothesis hW : (W mu p a < +oo)%E.
Hypothesis hLim : extended_order_limit (fun i => W (rho (phi i)) p a) (W mu p
  a).

(** Source for [nu_deformation_approximants_small_tails]:
    the two primary ordinary variations of 4.2.26, p. 427
    converge weakly on compactly supported tests, also on
    the chosen subsequence. The spherical cutoff estimate
    at the positive weights applies to each sequence used
    in the deformation on p. 431. *)
Lemma nu_deformation_approximants_small_tails :
  forall e : R, 0 < e -> exists delta : R, 0 < delta /\
  exists N, forall i, (N <= i)%N -> forall B : set E,
    (forall x, B x -> @cubical_retraction_weight R n p (a + x) <= delta) ->
    (measure_subset_upper_integral (rho (phi i)) B
      (partial_function_total (fun x : E =>
        @cubical_weight_power R n p (a + x))) <= e%:E)%E.
Proof.
have hCompact : @compact E (smooth_compact_carrier K).
  have hImage : @compact E ((fun x : XT => (x : E)) @` smooth_compact_carrier
  K).
    apply: continuous_compact (smooth_compact_is_compact K).
    exact: continuous_subspaceT (@euclidean_distribution_norm_to_inner R n).
  have e : ((fun x : XT => (x : E)) @` smooth_compact_carrier K) =
      smooth_compact_carrier K.
    apply/seteqP; split=> [x [y hy <-]|x hx]; first exact: hy.
    by exists x.
  by rewrite e in hImage.
have hOrd i := @deformation_variation_laws R h2 n p (Y i) (hR i).
have [hm [hr _]] := @nu_deformation_variation_laws R h2 n nu p T hT hM.
have hCarry := @nu_deformation_variation_carried R h2 n nu p K T Y
  (fun i => hR i) hT hTK hY hM.
have hWeak := @nu_deformation_ordinary_variations_weak_limit R h2 n nu
  p K T Y (fun i => hR i) hT hTK hY hM.
have hWeak' : @nu_deformation_compact_measure_limit R n
    (fun i => rho (phi i)) mu.
  move=> f hf; have [v [b [hV [hB [hLow hHigh]]]]] := hWeak f hf.
  exists (fun i => v (phi i)), b; split; first by move=> i; exact: hV.
  split=> //; split=> t ht.
    have [N hN] := hLow t ht.
    exists N=> i hi; exact: hN (phi i) (leq_trans hi (hPhi i)).
  have [N hN] := hHigh t ht.
  exists N=> i hi; exact: hN (phi i) (leq_trans hi (hPhi i)).
exact: (@nu_deformation_small_weight_tails_eventually R n
  (smooth_compact_carrier K) hCompact (fun i => rho (phi i)) mu p a
  (fun i => hOrd (phi i)) hm hr hCarry hWeak' hW hLim).
Qed.
End NuDeformationUnitTailAdapter.
