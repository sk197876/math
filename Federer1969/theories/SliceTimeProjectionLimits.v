(** Federer (1969), 4.3.9 (3), p. 446: a spatial test
    has the same compact pullback replacement for all
    contractions and slice quotients supported in the
    fixed time cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormRegularity
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockLinearMaps CurrentDomain CurrentSpaces CurrentCartesianDomain
  CurrentCartesianProjections CurrentHomotopyUP CurrentHomotopyDomain
  SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation SmoothPullbackCutoffTests
  CurrentProperPullbackTests CurrentProperSupport CurrentCompactMapProper CurrentLipschitzCompactImage
  CurrentPushforwardSealed CurrentPushforwardUP CurrentFlatSmoothPushforward
  CurrentWeakSequenceLimit FlatCurrentsUP MapSliceLimitExtension SliceTimeProducts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceTimeProjectionLimits.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N p : nat.
Local Notation X := (R_n R N).
Local Notation Nrm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNrm d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation A := (@current_homotopy_time_domain R setT).
Local Notation hA := (@current_homotopy_time_domain_open R setT (slice_time_full_interval R)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (Nrm N) U x.
Local Notation V := (@current_homotopy_product_domain R N setT U).
Local Notation hV := (@current_cartesian_domain_open R 1 N A U hA hU).
Local Notation CX := (@current_space R h2 N U hU p).
Local Notation CZ := (@current_space R h2 N.+1 V hV p).
Local Notation DX := (@current_test_space R h2 N U hU p).
Local Notation DZ := (@current_test_space R h2 N.+1 V hV p).
Local Notation valX := (@current_value R h2 N U hU p).
Local Notation valZ := (@current_value R h2 N.+1 V hV p).
Local Notation Flat := (@is_flat_current R h2 N.+1 p V hV).
Local Notation Spt := (@current_support R h2 N.+1 V hV p).
Local Notation q := (@euclidean_last_block_map R 1 N).
Local Notation hq := (@slice_time_projection_image R N U).
Local Notation hqL := (@slice_time_projection_local R N U hU).
Local Notation hqS := (@current_cartesian_last_projection_smooth R 1 N A U hA hU).
Local Notation Push S hS := (@slice_time_projected_current R h2 N U hU p S hS).
Local Notation hE := (@current_smooth_space_laws R h2 N U hU p).
Local Notation include := (smooth_test_inclusion hE).
Variable K : smooth_compact_set (hNrm N.+1) V.
Local Notation bound S := (Spt S `<=` smooth_compact_carrier K).

(** Source for [slice_time_projection_common_test]: the
    smooth pullback replacement of Federer 4.1.7, p. 359,
    agrees near the common compact support. Thus taking
    the projection in 4.3.9 (3), p. 446, is compatible
    with testing before passage to any of the limits. *)
Lemma slice_time_projection_common_test (psi : DX) :
  exists rho : DZ, forall S (hS : Flat S),
    bound S -> valX (Push S hS) psi = valZ S rho.
Proof.
have [J hJ] := smooth_test_support_bound hE psi.
have [replace [_ [W [hW [hKW [hWV hReplace]]]]]] :=
  @smooth_pullback_compact_locus_tests R h2 N.+1 N p V U hV hU
    (smooth_compact_carrier K) (smooth_compact_in_domain K) q hq hqS J K
    (fun z hz _ => hz).
exists (replace (include psi))=> S hS hSK.
have [L hL] := hS.
have hCompact := @flat_supported_current_compact R h2 N.+1 p V hV L S hL.
have hProper := @current_compact_map_proper R h2 N.+1 N p V U hV S
  q hq (norm_class_continuous (hqS 0%N)) hCompact.
rewrite /slice_time_projected_current
  (@current_flat_lipschitz_pushforward_smooth R h2 N.+1 N p V U hV hU
    q hq hqL S hS hqS hProper).
apply: (@CurrentPushforward.laws R h2 N.+1 N p V U hV hU
  S q hq hqS hProper psi (replace (include psi))).
exists W; split; first exact: hW.
split; first by move=> z hz; apply: hKW; exact: hSK.
exact: conj hWV (hReplace (include psi) hJ).
Qed.

(** Source for [slice_time_projection_weak_sequence]: the smooth
    approximation passage in Federer 4.3.9 (3), p. 446, uses
    the original compact replacement in 4.1.7, p. 359. *)
Lemma slice_time_projection_weak_sequence (S : nat -> CZ) (T : CZ)
    (hS : forall i, Flat (S i)) (hT : Flat T) :
  (forall i, bound (S i)) -> bound T ->
  @is_current_weak_sequence_limit R h2 N.+1 p V hV S T ->
  @is_current_weak_sequence_limit R h2 N p U hU
    (fun i => Push (S i) (hS i)) (Push T hT).
Proof.
move=> hSK hTK hLim psi eps heps.
have [rho hRho] := slice_time_projection_common_test psi.
have [J hJ] := hLim rho eps heps.
exists J=> i hi.
by rewrite (hRho _ (hS i) (hSK i)) (hRho _ hT hTK); exact: hJ i hi.
Qed.

(** Source for [slice_time_projection_weak_radial]: applying the
    projection to the radial slice limit of Federer 4.3.1,
    p. 437, gives the limit used in 4.3.9 (3), p. 446. *)
Lemma slice_time_projection_weak_radial (S : R -> CZ) (T : CZ)
    (hS : forall r, Flat (S r)) (hT : Flat T) :
  (forall r, bound (S r)) -> bound T ->
  (forall psi : DZ, map_slice_radial_limit (fun r => valZ (S r) psi) (valZ T psi)) ->
  forall psi : DX, map_slice_radial_limit (fun r => valX (Push (S r) (hS r)) psi)
    (valX (Push T hT) psi).
Proof.
move=> hSK hTK hLim psi eps heps.
have [rho hRho] := slice_time_projection_common_test psi.
have [d [hd hD]] := hLim rho eps heps.
exists d; split=> // r hr hrd.
by rewrite (hRho _ (hS r) (hSK r)) (hRho _ hT hTK); exact: hD r hr hrd.
Qed.
End SliceTimeProjectionLimits.
