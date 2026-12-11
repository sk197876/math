(** Federer (1969), 4.1.31(2), pp.389–390:
    the actual compact characteristic chart may
    be computed on the original source Z
    by psi. The ambient extension F is
    used only for its earlier area formula;
    their agreement is required on the actual
    compact source, as in 4.1.15. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic SmoothCompactSet
  CurrentSpaces CurrentSupportGeometry CurrentOpenRestriction CurrentOpenRestrictionSupport
  EuclideanCharacteristicCurrent CurrentCharacteristicSupportClosure
  FlatCurrentsUP CurrentFlatSupportNeighbourhoodRestriction
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzProofIndependence CurrentFlatLipschitzSourceNeighbourhood
  CurrentFlatLipschitzTargetNeighbourhood CurrentFlatLipschitzSupportAgreement
  MetricClosedBalls SubmanifoldCompactChartUP SubmanifoldCompactChartCurrent
  CurrentApproximationOpenRestriction NormOpenDomainLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section CoordinateChartImage.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation S := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NS := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNS := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ST := (real_norm_metric_space hNS).
Local Notation SI := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation FullS := (fun _ : S=>True).
Local Notation FullX := (fun _ : X=>True).
Local Notation hFullS := (fun (u : S) (_ : True)=>norm_full_domain_interior NS u).
Local Notation hFullX := (fun (x : X) (_ : True)=>norm_full_domain_interior NX x).
Variables U B : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Variable b : X.
Variables T0 : set X.
Variables V0 : set S.
Variables (phi : X->S) (psi : S->X).
Variables (T : set X) (Z : set S) (c : S) (r : R).
Variables (Phi : X->S) (F : S->X).
Hypothesis hPatch : @is_submanifold_compact_coordinate_patch R n m U B b
  T0 V0 phi psi T Z c r Phi F.
Hypothesis hZ : forall u,Z u->norm_domain_interior NS Z u.
Local Notation A := (@metric_closed_ball R SI c r).
Local Notation hA := (@submanifold_compact_coordinate_source_measurable R m c r).
Local Notation Source := (@euclidean_characteristic_current R h2 m A hA).
Local Notation hFlatSource := (@submanifold_compact_coordinate_source_flat R h2 m c r).
Local Notation restriction := (@current_open_restriction R h2 m m Z FullS
  hZ hFullS (fun _ _=>Logic.I)).
Local Notation J := (restriction Source).
Local Notation hPsiImage := (fun u (hu : Z u)=>compact_coordinate_inverse_image hPatch hu).
Local Notation hPsiLocal := (@metric_lipschitz_is_local R ST XT Z psi
  (compact_coordinate_inverse_lipschitz hPatch)).
Local Notation P := (@submanifold_compact_chart_current R h2 n j U B hU b
  T0 V0 phi psi T Z c r Phi F hPatch).

(** Source for [submanifold_coordinate_characteristic_support]:
    the actual characteristic current's support
    lies in the literal closed parameter ball.
    This uses only the preceding support-closure
    theorem and closedness of that ball.
    See Federer 4.1.31(2), pp. 389–390. *)
Theorem submanifold_coordinate_characteristic_support :
  @current_support R h2 m FullS hFullS m Source `<=` A.
Proof.
have hSupport := @euclidean_characteristic_current_support_closure R h2 m A hA.
have hClosed : @closed ST A := @metric_closed_ball_closed R ST c r.
move=> u hu; exact: hClosed u (@hSupport u hu).
Qed.

(** Source for [submanifold_coordinate_characteristic_flat]:
    the same actual characteristic current restricts
    to a member of the original flat
    union on Z. Its old compact flat
    index need not equal the source ball.
    See Federer 4.1.31(2), pp. 389–390. *)
Theorem submanifold_coordinate_characteristic_flat :
  @is_flat_current R h2 m m Z hZ J.
Proof.
have hSupport : @current_support R h2 m FullS hFullS m Source `<=` Z.
  exact (subset_trans submanifold_coordinate_characteristic_support
    (compact_coordinate_source_compact_inside hPatch)).
exact: (proj1 (@flat_current_support_neighbourhood_restriction R h2 m m
  FullS Z hFullS hZ (fun _ _=>Logic.I) Source hFlatSource hSupport)).
Qed.

(** Source for [submanifold_coordinate_chart_image]:
    psi's original Z-image is the same
    actual U-current as the compact ambient
    chart. Source and target restriction commute
    by the preceding neighbourhood laws, and
    support coincidence handles F versus psi.
    See Federer 4.1.31(2), pp. 389–390. *)
Theorem submanifold_coordinate_chart_image
    (hFlatJ : @is_flat_current R h2 m m Z hZ J) :
  @CurrentFlatLipschitzPushforward.value R h2 m n m Z U hZ hU
    psi hPsiImage hPsiLocal J hFlatJ= P.
Proof.
pose hFLocal := @metric_lipschitz_is_local R ST XT FullS F
  (compact_coordinate_inverse_extension_lipschitz hPatch).
pose hFLocalZ := @metric_local_lipschitz_domain_restriction R ST XT FullS Z F
  (fun _ _=>Logic.I) hFLocal.
pose hPsiFull := fun (u : S) (_ : Z u)=>Logic.I.
pose hFFull := fun (u : S) (_ : True)=>Logic.I.
pose hFFullZ := fun (u : S) (_ : Z u)=>Logic.I.
have hSupportSource : @current_support R h2 m FullS hFullS m Source `<=` Z.
  exact (subset_trans submanifold_coordinate_characteristic_support
    (compact_coordinate_source_compact_inside hPatch)).
have hSourceSame := @current_flat_lipschitz_pushforward_open_restriction R h2 m n m
  FullS Z FullX hFullS hZ hFullX (fun _ _=>Logic.I)
  F hFFull hFLocal Source hFlatSource hSupportSource hFlatJ.
have hSupportJ : @current_support R h2 m Z hZ m J `<=` A.
  move=> u hu; apply: submanifold_coordinate_characteristic_support.
  exact: (@current_open_restriction_support_subset R h2 m m Z FullS hZ hFullS
    (fun _ _=>Logic.I) Source u hu).
have hSameMap := @current_flat_lipschitz_support_agreement R h2 m n m
  Z FullX hZ hFullX F psi hFFullZ hPsiFull hFLocalZ hPsiLocal J hFlatJ
  (fun u hu=>compact_coordinate_inverse_extension_agreement hPatch (@hSupportJ u hu)).
have hTarget := @current_flat_lipschitz_target_neighbourhood_restriction R h2 m n m
  Z U FullX hZ hU hFullX psi hPsiImage hPsiFull
  (fun _ _=>Logic.I) hPsiLocal J hFlatJ.
rewrite /submanifold_compact_chart_current hSourceSame hSameMap.
exact: esym hTarget.
Qed.
End CoordinateChartImage.
