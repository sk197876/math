(** Federer (1969), 4.2.26, pp. 429 and 431. Apply the simultaneous
    weighted variation convergence to the actual paired integral
    approximants of a current and its boundary. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness SmoothCompactSet
  EuclideanDistributionMeasureContext CurrentSpaces CurrentBoundary
  CurrentBoundarySupport IntegralCurrentClassesUP IntegralCurrentInclusions
  MeasureUP MeasureAlmostUP RadonMeasureUP EuclideanLebesgueDimensions
  CubicalRetractionSymmetry ExtendedRealOrderLimit
  FlatChainsModNuCongruence FlatChainsModNuMass FlatChainsModNuBoundaryApprox
  NuDeformationTranslationIntegral NuDeformationTranslationVariation
  NuDeformationWeightedConvergencePair NuDeformationWeightedConvergenceCurrent
  NuDeformationPairedTranslationAdmissible.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationPairedTranslationLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation E := (inner_metric_space ip).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation IF d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation Mnu d := (@nu_mass R h2 n Full hFull nu d).
Local Notation Bd d := (@current_boundary R h2 n d Full hFull).
Local Notation spt d := (@current_support R h2 n Full hFull d).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation Cube := (@cubical_unit_cube R n).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation ModVar d := (@nu_deformation_variation R h2 n nu d).
Variable K : smooth_compact_set hNX Full.
Local Notation carrier := (smooth_compact_carrier K).
Local Notation Approx d := (@nu_approximating_sequence R h2 n Full hFull
  nu K d).
Local Notation Var d T hT :=
  (@nu_deformation_integral_variation R h2 n K d T hT).
Local Notation VarLaws d T hT :=
  (@nu_deformation_integral_variation_laws R h2 n K d T hT).
Local Notation Normal d T hT :=
  (@integral_current_normal_supported R h2 n Full hFull K d T hT).
Variable j : nat.
Variable T : C j.+1.
Variables (Rs : nat -> C j.+1) (Qs : nat -> C j).
Hypothesis hT : IF j.+1 T.
Hypothesis hTK : forall x, spt j.+1 T x ->
  norm_domain_interior NX carrier x.
Hypothesis hRApprox : Approx j.+1 T Rs.
Hypothesis hQApprox : Approx j (Bd j T) Qs.
Local Notation rho := (fun i => Var j.+1 (Rs i) (hRApprox.1 i)).
Local Notation sigma := (fun i => Var j (Qs i) (hQApprox.1 i)).
Local Notation mu := (ModVar j.+1 T).
Local Notation gamma := (ModVar j (Bd j T)).

(** Source for [nu_deformation_weighted_pair_current_almost]:
    Federer 4.2.26, p. 431. Use the same subsequence for the
    weighted ordinary variations in the two degrees, leveraging
    their weak and total variation convergence on pp. 426–427. *)
Lemma nu_deformation_weighted_pair_current_almost :
  (j < n)%N -> (Mnu j.+1 T < +oo)%E -> (Mnu j (Bd j T) < +oo)%E ->
  measure_almost_everywhere_on Leb Cube [set a |
    (W mu j.+1 a < +oo)%E /\ (W gamma j a < +oo)%E /\
    exists phi : nat -> nat,
      (forall i, (phi i < phi i.+1)%N) /\
      (forall i, (W (rho (phi i)) j.+1 a < +oo)%E /\
        (W (sigma (phi i)) j a < +oo)%E) /\
      extended_order_limit (fun i => W (rho (phi i)) j.+1 a) (W mu j.+1 a) /\
      extended_order_limit (fun i => W (sigma (phi i)) j a) (W gamma j a)].
Proof.
move=> hj hMF hNF.
have hjn : (j <= n)%N := leq_trans (leqnSn j) hj.
have hBd := nu_global_boundary_integral_flat hT.
have hBdK x : spt j (Bd j T) x -> norm_domain_interior NX carrier x.
  move=> hx; apply: hTK; exact: (current_boundary_support_subset (T:=T)) hx.
have hCompact : @compact E carrier.
  have hImage : @compact E ((fun x : XT => (x : E)) @` carrier).
    apply: continuous_compact (smooth_compact_is_compact K).
    exact: continuous_subspaceT (@euclidean_distribution_norm_to_inner R n).
  have e : ((fun x : XT => (x : E)) @` carrier) = carrier.
    apply/seteqP; split=> [x [y hy <-]|x hx]; first exact: hy.
    by exists x.
  by rewrite e in hImage.
have hR i : is_measure (rho i) /\ is_radon_measure (rho i) /\
    (rho i setT < +oo)%E.
  by have [hm hr _ hf] := VarLaws j.+1 (Rs i) (hRApprox.1 i).
have hQ i : is_measure (sigma i) /\ is_radon_measure (sigma i) /\
    (sigma i setT < +oo)%E.
  by have [hm hr _ hf] := VarLaws j (Qs i) (hQApprox.1 i).
have [hMu [hRadMu eMu]] := nu_deformation_variation_laws hT hMF.
have [hGamma [hRadGamma eGamma]] := nu_deformation_variation_laws hBd hNF.
pose hRepR i := (Normal j.+1 (Rs i) (hRApprox.1 i)).1.1.1.
pose hRepQ i := (Normal j (Qs i) (hQApprox.1 i)).1.1.1.
have hMuK := @nu_deformation_variation_carried R h2 n nu j.+1 K T Rs
  hRepR hT hTK hRApprox hMF.
have hGammaK := @nu_deformation_variation_carried R h2 n nu j K (Bd j T) Qs
  hRepQ hBd hBdK hQApprox hNF.
apply: (@nu_deformation_weighted_pair_almost R n carrier hCompact
  rho sigma mu gamma j.+1 j hj hjn hR hQ hMu hRadMu _ hGamma hRadGamma _
  hMuK hGammaK).
- by rewrite eMu.
- by rewrite eGamma.
- exact: (@nu_deformation_ordinary_variations_weak_limit R h2 n nu
    j.+1 K T Rs hRepR hT hTK hRApprox hMF).
- exact: (@nu_deformation_ordinary_variations_weak_limit R h2 n nu
    j K (Bd j T) Qs hRepQ hBd hBdK hQApprox hNF).
- exact: (@nu_deformation_ordinary_variations_total_limit R h2 n nu
    j.+1 K T Rs hRepR hT hRApprox hMF).
- exact: (@nu_deformation_ordinary_variations_total_limit R h2 n nu
    j K (Bd j T) Qs hRepQ hBd hQApprox hNF).
Qed.
End NuDeformationPairedTranslationLimit.
