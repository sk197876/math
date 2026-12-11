(** Federer (1969), 4.1.31, p. 391:
    the positive coefficient in the
    original global boundary-current comparison
    is one. Transport the actual
    currents through the original global
    C1 straightening, keep its arbitrary
    orientation sign, and apply the
    proved local unit-face comparison. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormClassOneUP NormRegularity NormDiffeomorphismUP
  NormLocalLipschitzScalarProduct NormGlobalDiffeomorphismTopology HomeomorphismUP
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentCoefficientNorms CurrentSpaces
  CurrentBoundary CurrentSupportExtensionality CurrentOpenRestriction
  FlatCurrentsUP CurrentLipschitzPushforwardSealed CurrentLipschitzPushforwardBasic
  EuclideanCharacteristicCurrent EuclideanDistributionMeasureContext
  EuclideanSubmanifoldUP RelativelyClosedSubmanifoldSubsetFinite
  CurrentBoundedOpenBoundaryProperties
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationCurrentLocallyFlat SubmanifoldOrientationDiffeomorphism
  SubmanifoldDiffeomorphismCurrentProper NormDiffeomorphismSubmanifoldImage
  SubmanifoldOrientationCurrentSection CurrentDiffeomorphismImageScalar
  GaussGreenBoundarySelfStraightening GaussGreenBoundaryCurrentSupport
  GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry GaussGreenSelfStraightenedGeometry
  GaussGreenDiffeomorphismBoundary GaussGreenLocalOrientationCoefficient
  TopDegreeDiffeomorphismSignSealed HausdorffMeasure MeasureUP MeasureBasic CoveringFamilyUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GlobalGaussGreenCoefficient.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation m := j.+1.
Local Notation n := j.+2.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Variable A : set X.
Hypothesis hOpen : @open XT A.
Hypothesis hBound : @metric_set_bounded R XT A.
Hypothesis hNonempty : exists x, A x.
Local Notation B := (@closure XT A `\` A).
Hypothesis hConnected : @connected XT B.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Local Notation hA := (@euclidean_distribution_measure_open R n A hOpen).
Local Notation E := (@euclidean_characteristic_current R h2 n A hA).
Local Notation T := (@current_boundary R h2 n m Full hFull E).
Variable r : R.
Hypothesis hR : 0 < r.
Variable zeta : set_type (B : set XT) -> VT.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m B zeta.
Variable P : @current_space R h2 n Full hFull m.
Hypothesis hP : @is_submanifold_orientation_current R h2 n m Full hFull B zeta P.
Hypothesis hEqual : T = r*:P.

(** Source for [gauss_green_global_orientation_coefficient_one]:
    determine the original nonnegative
    constancy coefficient by the local
    calculation in 4.1.31, p. 391.
    Original A may be disconnected,
    and the chosen coordinate map
    may reverse orientation. Neither causes
    a change of the unit conclusion. *)
Theorem gauss_green_global_orientation_coefficient_one : r = 1.
Proof.
have [hLocalT [hSupportT [_ hNonzeroT]]] :=
  @bounded_open_characteristic_boundary_properties R h2 j A hA hOpen hBound hNonempty.
have hSome : exists b : X, @current_support R h2 n Full hFull m T b.
  apply: contrapT=> hNone.
  have hEmpty : @current_support R h2 n Full hFull m T `<=` set0.
    move=> b hb; exfalso; apply: hNone; by exists b.
  have hZero := (@current_empty_support_iff_zero R h2 n m Full hFull T).1 hEmpty.
  by rewrite hZero eqxx in hNonzeroT.
have [b hbSupport] := hSome.
have hb : B b := @hSupportT b hbSupport.
have [F [g [hD [hCentre hFace]]]] :=
  @gauss_green_boundary_self_straightening_exists R m B b hB hb.
have [_ [hBoundImage [hNonemptyImage [hBoundaryImage [hConnectedImage
    [hManifoldImage [hFaceImage hOriginImage]]]]]]] :=
  @gauss_green_self_straightened_geometry R j A hOpen hBound hNonempty
    hConnected hB b hb F g hD hCentre hFace.
pose Aimage := F @` A.
pose Bimage := F @` B.
pose W := @gauss_green_unit_cube R n.
pose Face := @gauss_green_middle_face R m.
pose hW := @gauss_green_unit_cube_interior R n.
pose hHomeomorphism := @norm_global_diffeomorphism_homeomorphism R X X NX NX
  hNX hNX F g 1%N hD.
pose hOpenImage := @homeomorphism_with_inverse_open_map XT XT F g
  hHomeomorphism A hOpen.
pose hAimage := @euclidean_distribution_measure_open R n Aimage hOpenImage.
pose Eimage := @euclidean_characteristic_current R h2 n Aimage hAimage.
pose Timage := @current_boundary R h2 n m Full hFull Eimage.
have hConnectedBoundary : @connected XT (@closure XT Aimage `\` Aimage).
  by rewrite -hBoundaryImage.
have hManifoldBoundary : @is_euclidean_submanifold R n m 1
    (@closure XT Aimage `\` Aimage).
  by rewrite -hBoundaryImage.
have hOriginBoundary : (@closure XT Aimage `\` Aimage) 0.
  by rewrite -hBoundaryImage.
have hOriginSupport : @current_support R h2 n Full hFull m Timage 0 :=
  @gauss_green_boundary_subset_current_support R h2 j Aimage hOpenImage
    hBoundImage hNonemptyImage hConnectedBoundary hManifoldBoundary 0 hOriginBoundary.
have hRelative : @closed (subspace_topology.subspace (Full : set XT)) B.
  apply/closed_subspaceP; exists B; last reflexivity.
  exact: closedI (@closed_closure XT A) (open_closedC hOpen).
have hLocalFiniteB := @relatively_closed_submanifold_subset_compact_finite R n m
  B B Full hB (fun _ hx => hx) hRelative.
pose hFlatP := @submanifold_orientation_current_locally_flat R h2 n m Full hFull
  B zeta P (fun _ _ => Logic.I) hB hLocalFiniteB hZeta hP.
have hFlatScaled : @is_locally_flat_current R h2 n m Full hFull (r*:P).
  by rewrite -hEqual.
pose hImage := @norm_diffeomorphism_maps R X X NX NX hNX hNX
  Full Full F g 1%N hD.
pose hLocal := @norm_class_one_locally_metric_lipschitz R X X NX NX hNX hNX Full F
  ((@norm_class_firstP R X X NX NX hNX hNX Full F).1
    (norm_diffeomorphism_forward_class hD)).
pose Proper := @submanifold_diffeomorphism_current_proper R h2 n m
  Full Full hFull F g hD.
pose Push := @CurrentLipschitzPushforward.value R h2 n n m
  Full Full hFull hFull F hImage hLocal.
pose Pimage := Push P hFlatP (Proper P).
have hScalar := @current_diffeomorphism_image_scalar R h2 n m
  Full Full hFull hFull F g hD r P hFlatP hFlatScaled.
have hEqualImage := @current_lipschitz_pushforward_congruence R h2 n n m
  Full Full hFull hFull F hImage hLocal T (r*:P)
  hLocalT hFlatScaled (Proper T) (Proper (r*:P)) hEqual.
have hBoundaryImageCurrent := @gauss_green_diffeomorphism_characteristic_boundary
  R h2 m F g hD A hOpen hLocalT.
pose s := @TopDegreeDiffeomorphismSign.value R h2 n (ltn0Sn m) F g hD.
have hSign := (@TopDegreeDiffeomorphismSign.laws R h2 n (ltn0Sn m) F g hD).1.
have hGlobal : r*:Pimage = s*:Timage.
  exact: (eq_trans (esym hScalar) (eq_trans (esym hEqualImage) hBoundaryImageCurrent)).
have [chi [hChi hPimage]] := @submanifold_orientation_diffeomorphism R h2 n m
  Full Full B hFull hFull F g hD (fun _ _ => Logic.I) hB hLocalFiniteB
  (ltn0Sn j) zeta hZeta P hP.
have [eta [hEta hSection]] := @submanifold_orientation_current_equal_section
  R h2 n m Full W hFull hW (fun _ _ => Logic.I)
  Bimage Face chi hManifoldImage hChi Pimage hPimage hFaceImage.
pose restriction := @current_open_restriction R h2 n m W Full hW hFull
  (fun _ _ => Logic.I).
have hLocalCurrent : r*:restriction Pimage = s*:restriction Timage.
  have hRestricted := congr1 restriction hGlobal.
  by rewrite !linearZ in hRestricted.
exact: (@gauss_green_local_orientation_coefficient_one R h2 m Aimage Bimage
  hOpenImage hBoundaryImage hFaceImage hOriginSupport (ltn0Sn j)
  eta (restriction Pimage) hEta hSection r s (ltW hR) hSign hLocalCurrent).
Qed.
End GlobalGaussGreenCoefficient.
