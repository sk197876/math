(** Federer (1969), 4.1.31(2), pp.389–390:
    each point of the original submanifold
    has a connected relatively open patch,
    a nonnegative multiplicity and a continuous
    unit orienting field giving the actual
    local current action. Every comparison remains
    local; no global Hausdorff finiteness is added. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentBoundary CurrentSupportGeometry
  FlatCurrentsUP EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentSealed
  SubmanifoldCompactChartUP SubmanifoldSupportCoordinatePatch
  SubmanifoldCoordinateDifferential SubmanifoldCoordinateOrientation
  SubmanifoldCompactChartMeasure SubmanifoldCoordinateChartAgreement
  SubmanifoldLocalSignedChartConstancy SubmanifoldConnectedCoordinatePatch
  SubmanifoldConstancyPatchUP SubmanifoldConstancyPatchSign
  InnerMetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_local_constancy_exists]: the
    local theorem in the original proof
    of 4.1.31(2), pp.389–390. T is
    originally locally flat; relative closedness
    concerns only its extraneous support, and
    its boundary support avoids B. A
    representation of T is not assumed. *)
Theorem submanifold_local_constancy_exists
    (R : realType) (h2 : (1+1:R)!=0) n j
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (hBU : B `<=` U) (hB : @is_euclidean_submanifold R n j.+1 1%N B)
    (T : @current_space R h2 n U hU j.+1)
    (hLocal : @is_locally_flat_current R h2 n j.+1 U hU T)
    (hExtraneous : @closed (subspace (U : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))))
      (@current_support R h2 n U hU j.+1 T `\` B))
    (hBoundary : @current_support R h2 n U hU j
      (@current_boundary R h2 n j U hU T) `<=` U `\` B)
    b (hb : B b) :
  exists Q p eta,@is_submanifold_constancy_patch R h2 n j U hU B T b Q p eta.
Proof.
pose X := R_n R n.
pose S := R_n R j.+1.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
have [T0 [V0 [phi [psi [C [Z [c [r [Phi [F [hPatch hManifold]]]]]]]]]]] :=
  @submanifold_support_coordinate_patch_exists R h2 n j.+1 U hU B hBU hB
    T hExtraneous b hb.
have [k [W [hW [hWb [hWC hAgree]]]]] :=
  @submanifold_local_signed_chart_constancy R h2 n j U B hU b hb
    T0 V0 phi psi C Z c r Phi F hPatch T hLocal hBoundary hManifold.
have [D [O [hD [hDConnected [hDb [hDV [hO [hOb [hOW
    [hImage [hRelative hConnected]]]]]]]]]]] :=
  @submanifold_connected_coordinate_patch_exists R n j.+1 U B b
    T0 V0 phi psi C Z c r Phi F hPatch hb W hW hWb hWC.
pose Q := B `&` O.
have hOC : O `<=` C := subset_trans hOW hWC.
have hOT0 : O `<=` T0 := subset_trans hOC (compact_coordinate_target_subset hPatch).
have [L [hL [hInjective hRange]]] := @submanifold_coordinate_inverse_differential R n j.+1
  B T0 V0 phi psi (compact_coordinate_original_chart hPatch).
pose eta := @submanifold_coordinate_orientation R h2 n j.+1 Q phi L.
have hEta := @submanifold_coordinate_orientation_laws R h2 n j.+1
  B T0 V0 phi psi (compact_coordinate_original_chart hPatch)
  L hL hInjective hRange O hO hOT0.
have hQData := @submanifold_compact_chart_finite_patch R n j.+1 U B b
  T0 V0 phi psi C Z c r Phi F hPatch hB O hO hOC.
have hCU : C `<=` U := subset_trans
  (@subset_closure (inner_metric_space (@euclidean_inner_productP R n)) C)
  (compact_coordinate_target_closure_inside hPatch).
have hOU : O `<=` U := subset_trans hOC hCU.
have hQU : Q `<=` U by move=> x hx; exact (@hOU x hx.2).
have hFinite := @submanifold_compact_chart_patch_compact_finite R n j.+1 U B b
  T0 V0 phi psi C Z c r Phi F hPatch hB O hO hOC.
pose P := @SubmanifoldOrientationCurrent.value R h2 n j.+1 U hU Q eta
  hQU hQData.1 hFinite hEta.
have hP := @SubmanifoldOrientationCurrent.laws R h2 n j.+1 U hU Q eta
  hQU hQData.1 hFinite hEta.
have hChartAction := @submanifold_coordinate_chart_test_agreement R h2 n j
  U B hU hB b T0 V0 phi psi C Z c r Phi F hPatch
  O hO hOC L hL hInjective hEta P hP.
have hGerm : exists O' : set X,
    @open XT O' /\ O' b /\ O' `<=` U /\ B `&` O'=Q /\
    exists P' : @current_space R h2 n U hU j.+1,
      @is_submanifold_orientation_current R h2 n j.+1 U hU Q eta P' /\
      forall alpha : @current_test_space R h2 n U hU j.+1,
        @current_test_support R h2 n j.+1 U hU alpha `<=` O' ->
        @current_value R h2 n U hU j.+1 T alpha=
          k*@current_value R h2 n U hU j.+1 P' alpha.
  exists O; split; first exact: hO.
  split; first exact: hOb.
  split.
  - exact hOU.
  split; first reflexivity.
  exists P; split; first exact: hP.
  move=> alpha hAlpha.
  have hAlphaW : @current_test_support R h2 n j.+1 U hU alpha `<=` W.
    exact: subset_trans hAlpha hOW.
  rewrite (hAgree alpha hAlphaW) -(hChartAction alpha hAlpha).
  reflexivity.
have [p [eta' hFinal]] := @submanifold_constancy_patch_nonnegative_exists R h2 n j
  U hU B T b Q k eta (conj hb hOb) (fun x hx=>hx.1)
  hRelative hConnected hEta hGerm.
by exists Q,p,eta'.
Qed.
