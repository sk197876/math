(** Federer (1969), 4.2.26, pp. 425 and 431. Support
    displacement by the ordinary approximants passes to
    the modular limits in the deformation. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentBoundarySupport
  EuclideanClosedSupportTube IntegralCurrentClassesUP FlatChainsModNuCongruence
  FlatChainsModNuBoundary FlatChainsModNuNormalMass
  NuDeformationApproximationSupportTube
  NuDeformationApproximationSupportSequence
  NuDeformationLimitFlat NuDeformationLimitSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitSupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable nu : nat.
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation bd m := (@current_boundary R h2 n m Full hFull).
Local Notation spt m := (@current_support R h2 n Full hFull m).
Local Notation sptNu m := (@nu_support R h2 n Full hFull nu m).
Local Notation IF m := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation q := (@nu_deformation_approximation_error R).

(** Source for [nu_deformation_boundary_support]:
    for the intersection defining the modular support in
    Federer 4.2.26, p. 425, every representative yields a
    boundary representative with smaller support by 4.1.7.
    This supplies the nested support bounds on p. 431. *)
Lemma nu_deformation_boundary_support j (T : C j.+1) :
  sptNu j (bd j T) `<=` sptNu j.+1 T.
Proof.
move=> x hx Y [K hY] hCong.
have hB : IF j (bd j Y) by exists K; exact: nu_flat_boundary_integral_flat.
have hBC := @nu_congruent_boundary R h2 n Full hFull nu j Y T hCong.
have hS := hx (bd j Y) hB hBC.
exact: (@current_boundary_support_subset R h2 n j Full hFull Y x hS).
Qed.

(** Source for [nu_deformation_primary_limit_support]:
    the shrinking ordinary supports about the modular
    support pass the displacement 2n of Federer 4.2.9(4)
    to the modular limit in 4.2.26, p. 431. *)
Lemma nu_deformation_primary_limit_support m p (K : smooth_compact_set hNX Full)
    (T : C m) (W : C p) (Y : nat -> C p) (phi : nat -> nat) :
  IF m T ->
  @is_integral_flat_current_supported_in R h2 n Full hFull p K W ->
  (forall i, @is_integral_flat_current_supported_in R h2 n Full hFull p K (Y
  i)) ->
  @nu_deformation_flat_limit R h2 n Full hFull nu K p W Y ->
  (forall i, (i <= phi i)%N) ->
  (forall i, spt p (Y i) `<=` tube (tube (sptNu m T) (q (phi i))) (2*n%:R)) ->
  sptNu p W `<=` tube (sptNu m T) (2 * n%:R).
Proof.
move=> hT hW hY hLim hPhi hSupp.
have hComp := @nu_deformation_support_compact R h2 n Full hFull nu m T hT.
have hRadius : 0 <= 2 * (n%:R : R) by rewrite mulr_ge0 ?ler0n.
apply: (@nu_deformation_limit_support_tubes R h2 n nu p K W Y
  (sptNu m T) (2*n%:R) (fun i => q (phi i)) hW hY hLim hComp hRadius).
  move=> e he.
  have [N hN] := @nu_deformation_approximation_error_small R e he.
  exists N=> i hi; exact: hN (phi i) (leq_trans hi (hPhi i)).
move=> i x hx.
rewrite addrC.
exact: (@euclidean_closed_support_tube_nested R n (sptNu m T)
  (q (phi i)) (2*n%:R) x (hSupp i x hx)).
Qed.
End NuDeformationUnitSupport.
