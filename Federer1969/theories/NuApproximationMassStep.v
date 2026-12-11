(** Federer (1969), 4.2.19, pp. 415–417, for the
    modular approximation on p. 432. Choose the supported
    diffeomorphism and an ordinary polyhedral approximant
    with arbitrarily small modular mass error. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic CurrentSpaces
  CurrentBoundary CurrentMassSealed
  CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBoundary RectifiableCurrentPushforward
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions PolyhedralCurrentUnion
  EuclideanClosedSupportTube
  IntegralApproximationTheorem FlatChainsModNuCongruence
  FlatChainsModNuPolyhedral FlatChainsModNuMass FlatChainsModNuMassApprox
  FlatChainsModNuNormalMass FlatChainsModNuSlice FlatChainsModNuSliceLimit
  FlatChainsModNuVariationNegate NuDeformationMassZero NuDeformationStatement
  NuDeformationClasses
  NuDeformationApproximationSupportTube NuClosureConsequences
  NuApproximationStatement NuApproximationMassTransport NuApproximationBoundary
  NuApproximationPush NuBoundaryChartPush NuSubmanifoldModularImage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuApproximationMassStep.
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
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation bd j := (@current_boundary R h2 n j Full hFull).
Local Notation IF m := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Flat m := (@is_flat_current R h2 n m Full hFull).
Local Notation Rect m := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation Cong m := (@nu_congruent R h2 n Full hFull nu m).
Local Notation spt m := (@current_support R h2 n Full hFull m).
Local Notation sup m := (@nu_support R h2 n Full hFull nu m).
Local Notation Mnu m := (@nu_mass R h2 n Full hFull nu m).
Local Notation Nnu m := (@nu_normal_mass R h2 n Full hFull nu m).
Local Notation PolyMod m := (@nu_deformation_in_class R h2 n nu m
  (@nu_polyhedral_classes R h2 n Full hFull nu m)).
Local Notation Poly m := (@is_integral_polyhedral_current R h2 n m Full hFull).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation im := (fun (_ : X) (_ : True) => I).
Local Notation Push m f hf T hT := (@CurrentFlatLipschitzPushforward.value
  R h2 n n m Full Full hFull hFull f im hf T hT).

(** Source for [nu_approximation_mass_step]: the small
    mass after straightening in Federer 4.2.19, p. 417,
    with modular mass and support for 4.2.26, p. 432. *)
Theorem nu_approximation_mass_step j (T : C j.+1) (hT : Flat j.+1 T) d rho :
  (0 < nu)%N -> IF j.+1 T -> (Nnu j.+1 T < +oo)%E -> PolyMod j (bd j T) ->
  0 < d -> 0 < rho -> exists (P : C j.+1) (f g : X -> X)
    (hf : @is_locally_metric_lipschitz R XT XT Full f),
    let U := Push j.+1 f hf T hT in
    Poly j.+1 P /\ spt j.+1 P `<=` tube (sup j.+1 T) d /\
    @nu_approximation_near_identity R n (sup j.+1 T) d f g /\
    @is_metric_lipschitz_bound R XT XT Full f (1+d) /\
    (forall x, sup j (bd j T) x -> f x = x) /\
    IF j.+1 U /\ (Nnu j.+1 U < +oo)%E /\
    sup j.+1 U `<=` tube (sup j.+1 T) d /\
    PolyMod j (bd j U) /\ (Mnu j.+1 (U - P) < rho%:E)%E.
Proof.
move=> hNu hTI hN hPoly hd hrho.
pose B := sup j (bd j T).
have hBI := nu_global_boundary_integral_flat hTI.
have hBC := @nu_deformation_support_compact R h2 n Full hFull nu j (bd j T) hBI.
change (is_true ((Mnu j.+1 T + Mnu j (bd j T)) < +oo)%E) in hN.
have hM := le_lt_trans (leeDl _ (@nu_mass_ge0 R h2 n Full hFull nu j (bd j
  T))) hN.
have hMB := le_lt_trans (leeDr _ (@nu_mass_ge0 R h2 n Full hFull nu j.+1 T)) hN.
have [S [hS [hTS [_ hST]]]] :=
  @federer_4_2_26_finite_mass_representative R h2 n nu hNu j.+1 T hTI hM.
have [hSF hSM] := rectifiable_current_is_flat_finite_mass hS.1.
pose hSR := @current_finite_mass_representation R h2 n j.+1 Full hFull S hSM.
have hZero := @nu_approximation_boundary_variation_null R h2 n nu j T S hSR
  hS hPoly.
have [P [f [g [hP [hPS [hG [hFixed hError]]]]]]] :=
  @nu_approximation_ordinary_flatten_mass_full R h2 n j.+1 hFull S hSR B d rho
    hS.1 hBC hZero hd hrho.
have hL0 : 0 <= 1+d := addr_ge0 ler01 (ltW hd).
have hL : @is_metric_lipschitz_bound R XT XT Full f (1+d).
  split; first exact hL0.
  move=> x y _ _; rewrite !real_norm_metric_distanceE.
  exact (@nu_approximation_forward_bound R n (spt j.+1 S) d f g hG x y).
pose hf := metric_lipschitz_is_local (metric_lipschitz_of_bound hL).
pose U := Push j.+1 f hf T hT.
pose W := Push j.+1 f hf S hSF.
have hUI := @nu_boundary_chart_push_integral_flat R h2 n n f hf j.+1 T hT hTI.
have hSI := rectifiable_current_is_integral_flat hS.1.
have hUC := @nu_boundary_chart_push_congruent R h2 n n nu f hf j.+1
  T S hT hSF hTI hSI hTS.
have hTotal : (Nnu j.+1 U < +oo)%E.
  apply: le_lt_trans (@nu_approximation_push_normal_mass R h2 n nu f hf
    (1+d) hL j.+1 T hT _ hTI) _.
    by rewrite lerDl (ltW hd).
  apply: lte_mul_pinfty => //.
  by rewrite lee_fin exprn_ge0.
have hBF : Flat j (bd j T) := integral_flat_current_is_flat hBI.
have hBR := (@nu_closure_rectifiable_class_mass R h2 n nu hNu j
  (bd j T)).2 (conj hBI hMB).
have hB' := @nu_submanifold_fixed_rectifiable_class R h2 n nu j
  f hf (bd j T) hBF hNu hBR hFixed.
have hPU : PolyMod j (bd j U).
  rewrite /U (@current_flat_lipschitz_pushforward_boundary R h2 n n j Full Full
    hFull hFull f im hf T hT hBF).
  have hImageBI := @nu_boundary_chart_push_integral_flat R h2 n n f hf j
    (bd j T) hBF hBI.
  exact: (@nu_deformation_in_class_congruent R h2 n nu j
    (@nu_polyhedral_classes R h2 n Full hFull nu j) _ _ hImageBI hBI hB').2
  hPoly.
have hRW : Rect j.+1 W.
  have [J hJ] := hS.1.
  exists (@current_lipschitz_compact_image R n n Full Full hFull f im hf J).
  exact: (@rectifiable_current_lipschitz_pushforward R h2 n n j.+1
    Full Full hFull hFull f im hf J S hSF hJ).
have hRP : Rect j.+1 P := integral_current_is_rectifiable
  (integral_polyhedral_current_is_integral hP).
have [K hK] := @nu_flat_global_rect_sub R h2 n Full hFull j.+1 P W hRP hRW.
have hM0 : (Mnu j.+1 (U - P) < rho%:E)%E.
  have hWP := @nu_congruent_sub R h2 n Full hFull nu j.+1 U W P P hUC
    (@nu_deformation_congruent_refl R h2 n Full hFull nu j.+1 P).
  rewrite (federer_4_2_26_mass_congruence hWP) -opprB nu_mass_negate.
  exact: le_lt_trans (@nu_mass_le_rect_mass R h2 n Full hFull nu K j.+1
    (P - W) hK) (hError hf hSF).
exists P, f, g, hf; split=> //; split.
  move=> x hx.
  exact (@euclidean_closed_support_tube_mono R n (spt j.+1 S) (sup j.+1 T)
    d d hST (lexx d) x (hPS x hx)).
split.
  have [hD hG1 hG2 hG3 hG4] := hG.
  by constructor=> // x hx; apply: hG4 => a ha; exact: hx a (hST a ha).
split=> //; split=> //; split=> //; split=> //; split; last by split.
move=> x hx.
have hSup := @nu_approximation_push_carrier R h2 n nu f hf j.+1
  T S hT hSF hTI hSI hTS.
have [a ha <-] := hSup x hx.
apply: (@integral_approximation_image_tube R n f d
  (nu_approximation_displacement hG) (sup j.+1 T)).
by exists a; first exact: hST a ha.
Qed.
End NuApproximationMassStep.
