(** Federer (1969), 4.2.15, p. 412, modulo nu on p. 431:
    the radial retraction fixes a prescribed modular boundary
    and does not increase modular mass. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces CurrentBoundary
  CurrentBoundarySupport SmoothCompactSet SmoothCompactNeighbourhoods
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentAlgebra
  IntegralCurrentMonotone IntegralCurrentUnionInclusions
  FlatCurrentFinite FlatCurrentsUP BoundaryRectifiabilityRetraction
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzPushforwardBoundary
  CurrentFlatLipschitzSupportAgreement CurrentFlatLipschitzPushforwardSealed
  CurrentFlatIdentityPushforward
  CurrentLipschitzCompactImage LipschitzUP LipschitzConstant LipschitzBasic
  FlatChainsModNuCongruence FlatChainsModNuSize FlatChainsModNuMass
  FlatChainsModNuBoundary
  FlatChainsModNuMassApprox FlatChainsModNuInterior FlatChainsModNuPushforward
  FlatChainsModNuRetract NuMassPushBound IntegralClosureBall
  BoundaryRectifiabilityLocalReplacement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryDensityRadialFilling.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation gif p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation gifIn J p :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p J).
Local Notation flat p := (@is_flat_current R h2 n p Full hFull).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation Fnu J p := (@nu_flat_size R h2 n Full hFull J nu p).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation int J := (norm_domain_interior NX (smooth_compact_carrier J)).
Local Notation B a r := (@closed_ball_index R n a r).
Variable a : X.
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation pmap := (@centred_ball_retraction R n a r).
Local Notation hIm := (fun (x : X) (_ : Full x) => (Logic.I : Full (pmap x))).
Local Notation hLoc := (@centred_ball_retraction_local R n a r hr).
Local Notation Push p T hT := (@CurrentFlatLipschitzPushforward.value R h2 n n p
  Full Full hFull hFull pmap hIm hLoc T hT).

(** Source for [nu_boundary_density_radial_congruence]: applying the
    4.2.26 pushforward inequality, p. 424, to the radial retraction
    of the prescribed ball in Federer 4.2.15, p. 412. *)
Local Lemma nu_boundary_density_radial_congruence d
    (S Q : C d) (hS : flat d S) (hQ : flat d Q) :
  gif d S -> gif d Q -> cong d S Q -> cong d (Push d S hS) (Push d Q hQ).
Proof.
move=> [J hJ] [E hE] [F hF].
pose K := smooth_compact_union (smooth_compact_union J E) F.
have hJK : smooth_compact_carrier J `<=` smooth_compact_carrier K.
  by move=> x hx; left; left.
have hEK : smooth_compact_carrier E `<=` smooth_compact_carrier K.
  by move=> x hx; left; right.
have hFK : smooth_compact_carrier F `<=` smooth_compact_carrier K.
  by move=> x hx; right.
have hD : gifIn K d (S - Q) := integral_flat_current_subtract_supported
  (integral_flat_current_compact_monotone hJK hJ)
  (integral_flat_current_compact_monotone hEK hE).
have hD0 : Fnu K d (S - Q) = 0%E.
  apply/eqP; rewrite eq_le
    (@nu_flat_size_nonnegative R h2 n Full hFull K nu d (S - Q)) andbT.
  by rewrite -hF; exact: nu_flat_size_mono hFK.
have hFlat : flat d (S - Q) := integral_flat_current_is_flat (ex_intro _ K hD).
have hLip : @is_metric_lipschitz R XT XT (smooth_compact_carrier K) pmap.
  exists 1; split; first exact: ltr01.
  exact: (@metric_lipschitz_bound_restrict R XT XT setT
    (smooth_compact_carrier K) pmap 1 (smooth_compact_in_domain K)
    (@centred_ball_retraction_lipschitz_bound R n a r hr)).
pose L := metric_lipschitz_constant hLip.
have hLeast := metric_lipschitz_constant_specification hLip.
have hBound := @federer_4_2_26_pushforward_bound R h2 n n
  Full Full hFull hFull pmap hIm hLoc K nu d (S - Q) hFlat L hD hLeast.
rewrite hD0 mule0 (@nu_flat_push_sub R h2 n n Full Full hFull hFull
  pmap hIm hLoc d S Q hS hQ hFlat) in hBound.
eexists; apply/eqP; rewrite eq_le nu_flat_size_nonnegative andbT.
exact: hBound.
Qed.

(** Source for [nu_boundary_density_radial_filling]: the 1-Lipschitz
    ball retraction in Federer 4.2.15, p. 412, preserves the modular
    boundary by 4.2.26, p. 424, and its mass bound by p. 430. *)
Lemma nu_boundary_density_radial_filling d (S : C d.+1) (Q : C d) :
  gif d.+1 S -> gif d Q -> cong d (bd d S) Q ->
  spt d Q `<=` smooth_compact_carrier (B a r) ->
  exists P : C d.+1, gif d.+1 P /\
    cong d (bd d P) Q /\ (Mnu d.+1 P <= Mnu d.+1 S)%E /\
    spt d.+1 P `<=` smooth_compact_carrier (B a r).
Proof.
move=> hS hQ eB hQK.
have hSF := integral_flat_current_is_flat hS.
have hQF := integral_flat_current_is_flat hQ.
have hBS := nu_global_boundary_integral_flat hS.
have hBF := integral_flat_current_is_flat hBS.
pose P := Push d.+1 S hSF.
have [J hSJ] := hS.
have hPF := @nu_flat_push_integral_flat R h2 n n Full Full hFull hFull
  pmap hIm hLoc J d.+1 S hSF hSJ.
exists P; split; first by eexists; exact: hPF.
split.
  rewrite /P (@current_flat_lipschitz_pushforward_boundary R h2 n n d
    Full Full hFull hFull pmap hIm hLoc S hSF hBF).
  have hC := nu_boundary_density_radial_congruence hBF hQF hBS hQ eB.
  have eQ : Push d Q hQF = Q.
    rewrite (@current_flat_lipschitz_support_agreement R h2 n n d Full Full
      hFull hFull pmap (fun x => x) hIm (fun _ _ => I) hLoc
      (@identity_local_lipschitz R n) _ hQF).
      exact: current_flat_lipschitz_identity_pushforward.
    by move=> x hx; apply: centred_ball_retraction_inner; exact: hQK.
  by rewrite eQ in hC.
split.
  have hL := @centred_ball_retraction_lipschitz_bound R n a r hr.
  have hPush := @federer_4_2_26_mass_pushforward_bound R h2 n n Full Full
    hFull hFull pmap hIm hLoc nu d.+1 S hSF 1 hS hL.
  by rewrite expr1n mul1e in hPush.
move=> x hx.
have [y _ <-] := @current_flat_lipschitz_pushforward_support R h2 n n d.+1
  Full Full hFull hFull pmap hIm hLoc S hSF x hx.
exact: centred_ball_retraction_ball.
Qed.
(** Source for [nu_boundary_density_flat_size_of_filling]: the local
    replacement error in Federer 4.2.15, p. 412, is bounded by the
    mass of a filling in a fixed ball. Use the retract monomorphism
    of 4.2.26, p. 425, for its boundary congruence. *)
Lemma nu_boundary_density_flat_size_of_filling d (S : C d.+1) (D : C d) :
  gif d.+1 S -> gif d D -> cong d (bd d S) D ->
  spt d.+1 S `<=` int (B a r) -> spt d D `<=` int (B a r) ->
  (Fnu (B a r) d D <= Mnu d.+1 S)%E.
Proof.
move=> hS hD [E hE] hSJ hDJ.
have hRet := @integral_closure_ball_retract R n a r (ltW hr).
have hSI := @federer_4_2_26_interior_integral_flat R h2 n Full hFull
  (B a r) d.+1 S hS hSJ.
have hDI := @federer_4_2_26_interior_integral_flat R h2 n Full hFull
  (B a r) d D hD hDJ.
have hBd := nu_flat_boundary_integral_flat hSI.
have hZI := integral_flat_current_subtract_supported hBd hDI.
have hZ0 := @nu_flat_retract_null R h2 n Full hFull nu (B a r) E d
  (bd d S - D) hRet hZI hE.
have hFS := @federer_4_2_26_mass_flat_le R h2 n Full hFull nu (B a r)
  d.+1 S hS hSJ.
have hFB := @federer_4_2_26_boundary_bound R h2 n Full hFull (B a r) nu d S.
have eD : D = bd d S + - (bd d S - D) by rewrite opprB addrC subrK.
rewrite {1}eD.
apply: le_trans (@nu_flat_size_add_any R h2 n Full hFull nu (B a r) d _ _) _.
by rewrite nu_flat_size_opp hZ0 adde0; exact: le_trans hFB hFS.
Qed.
End NuBoundaryDensityRadialFilling.
