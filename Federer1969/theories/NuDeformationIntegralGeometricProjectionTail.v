(** Federer (1969), 4.2.13, p. 410, modulo nu in 4.2.26, p. 431.
    The weighted tail estimates the difference between the ordinary
    admissible pushforward and a fixed positive cutoff image. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentDomain CurrentSpaces CurrentMassSealed
  NormalisedCurrentSealed CurrentSlicesUP AdmissibleDeformationUP
  AdmissibleDeformationImage AdmissibleDeformationPushforward
  AdmissibleDeformationPushforwardValue AdmissibleDeformationLimit
  AdmissibleDeformationRectifiable IntegralCurrentClassesUP
  IntegralCurrentUnionInclusions FlatChainsModNuMass FlatChainsModNuMassApprox
  FlatChainsModNuSlice NuDeformationIntegralGeometricNearImage
  MeasureDensity SummableRealFunctionUP NuDeformationRectifiableImageCutoffs.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricProjectionTail.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Variable v : X -> R.
Hypothesis hv : is_admissible_weight v.
Variable f : X -> X.
Hypothesis hf : is_admissible_function v f.
Local Notation Im := (@admissible_image R h2 n n v hv f hf m).
Local Notation sup r := (@current_slice_strict_superlevel R n Full v r).
Variable T : C.
Hypothesis hT : is_admissible_degree_current v T.
Local Notation hR := hT.1.1.1.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m Full hFull T hR).
Local Notation Tr := (@nu_admissible_rectifiable_cutoff R h2 n m v hv T hR).
Local Notation P := (@admissible_degree_pushforward R h2 n n v hv f hf m T hT).
Local Notation psi := (measure_with_density mu (real_total_integrand
  (fun x : UT => admissible_weight_power v m (set_val x)))).

(** Source for [nu_deformation_integral_geometric_projection_tail_mass]:
    send the smaller cutoff to zero in the difference estimate of
    Federer 4.2.2, p. 397, keeping the fixed weighted tail for the
    projection argument of 4.2.13, p. 410. *)
Lemma nu_deformation_integral_geometric_projection_tail_mass r : 0 < r ->
  (M (P - Im (Tr r)) <= psi (sup 0%R `&` ~` sup r))%E.
Proof.
move=> hr.
have [hLim _ _] := @admissible_degree_pushforward_limit R h2 n n
  v hv f hf m T hT.
have hShift : @is_admissible_limit R h2 n m Full hFull
    (fun s => Im (Tr s) - Im (Tr r)) (P - Im (Tr r)).
  move=> e he.
  have [d [hd hE]] := hLim e he.
  exists d; split=> // s hs hsd.
  have eShift : (P - Im (Tr r)) - (Im (Tr s) - Im (Tr r)) = P - Im (Tr s).
    by rewrite opprB addrA subrK.
  rewrite eShift; exact: hE.
apply: (admissible_limit_mass_bound hShift hr)=> s hs hsr.
exact: (@admissible_image_difference R h2 n n v hv f hf m T hT
  s r hs (ltW hsr)).
Qed.
Local Notation rect := (@is_rectifiable_current R h2 n Full hFull m).
Variable nu : nat.
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu m).

(** Source for [nu_deformation_integral_geometric_projection_mass]:
    the 4.2.13 projection estimate for the actual admissible image,
    from the modular cutoff mass plus the ordinary weighted tail,
    using the mass subadditivity of Federer 4.2.26, p. 427. *)
Lemma nu_deformation_integral_geometric_projection_mass r :
  0 < r -> rect T ->
  (Mnu P <= Mnu (Im (Tr r)) + psi (sup 0%R `&` ~` sup r))%E.
Proof.
move=> hr hRect.
have hP : rect P := admissible_degree_pushforward_rectifiable hv hf hT hRect.
have hS := @nu_admissible_rectifiable_cutoff_domain R h2 n m v hv T hR r hr.
have hCut := @nu_admissible_rectifiable_cutoff_rectifiable R h2 n m v hv
  T hR r hRect.
have hQ := nu_deformation_integral_geometric_rectifiable_image hv hf hCut hS.
have hD := nu_flat_global_rect_sub hP hQ.
have [J hJD] := hD.
have hBound := nu_deformation_integral_geometric_projection_tail_mass hr.
have eP : P = Im (Tr r) + (P - Im (Tr r)).
  by rewrite addrC subrK.
rewrite {1}eP.
apply: le_trans (federer_4_2_26_mass_subadditive nu
  (rectifiable_current_is_integral_flat hQ)
  (rectifiable_current_is_integral_flat hD)) _.
exact: leeD (lexx _) (le_trans (nu_mass_le_rect_mass nu hJD) hBound).
Qed.
End NuGeometricProjectionTail.
