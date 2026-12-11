(** Federer (1969), 4.1.31, p. 391:
    the original Gauss–Green boundary is
    the ACTUAL opaque orientation current
    of its connected class-one boundary.
    All local Hausdorff finiteness needed
    by that current is derived
    from the original bounded-open hypotheses. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentCoefficientNorms CurrentSpaces
  CurrentBoundary EuclideanCharacteristicCurrent EuclideanDistributionMeasureContext
  RelativelyClosedSubmanifoldSubsetFinite
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationCurrentSealed SubmanifoldOrientationIntegralLaws
  GaussGreenOrientationUP GaussGreenOrientationSealed
  HausdorffMeasure MeasureUP MeasureBasic CoveringFamilyUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [gauss_green_boundary_local_hausdorff_finite]:
    the orientation-current input in
    the original Gauss–Green theorem,
    4.1.31, p. 391, is
    a consequence of compactness of
    the boundary and the existing
    compact-submanifold measure theorem. No
    perimeter or measure bound is
    added as a caller premise. *)
Theorem gauss_green_boundary_local_hausdorff_finite
    (R : realType) (j : nat)
    (A : set (R_n R j.+1))
    (hOpen : @open (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A)
    (hBound : @metric_set_bounded R (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A)
    (hB : @is_euclidean_submanifold R j.+1 j 1
      (@closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A `\` A)) :
  forall K : set (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R j.+1))),
    compact K ->
    (@hausdorff_measure R (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) j
      ((@closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A `\` A) `&` K) < +oo)%E.
Proof.
move=> K hK.
pose XT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R j.+1)).
pose B := @closure XT A `\` A.
have hRelative : @closed (subspace_topology.subspace (setT : set XT)) B.
  apply/closed_subspaceP; exists B; last reflexivity.
  exact: closedI (@closed_closure XT A) (open_closedC hOpen).
exact: (@relatively_closed_submanifold_subset_compact_finite R j.+1 j B B setT
  hB (fun _ hx => hx) hRelative K hK (fun _ _ => Logic.I)).
Qed.

Section ActualGaussGreenCurrentIdentity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Variable A : set X.
Hypothesis hOpen : @open XT A.
Hypothesis hBound : @metric_set_bounded R XT A.
Hypothesis hNonempty : exists x, A x.
Local Notation B := (@closure XT A `\` A).
Hypothesis hConnected : @connected XT B.
Hypothesis hB : @is_euclidean_submanifold R n j 1 B.
Local Notation zeta := (@GaussGreenOrientation.value R h2 j A hOpen hBound
  hNonempty hConnected hB).
Let hLaws := @GaussGreenOrientation.laws R h2 j A hOpen hBound
  hNonempty hConnected hB.
Let hFinite := fun (K : set XT) (hK : compact K) (_ : K `<=` Full) =>
  @gauss_green_boundary_local_hausdorff_finite R j A hOpen hBound hB K hK.
Local Notation P := (@SubmanifoldOrientationCurrent.value R h2 n j Full hFull
  B zeta (fun _ _ => Logic.I) hB hFinite hLaws.1).
Local Notation E := (@euclidean_characteristic_current R h2 n A
  (@euclidean_distribution_measure_open R n A hOpen)).

(** Source for [gauss_green_actual_current_identity]:
    the printed current identity in
    4.1.31, p. 391, for
    the original boundary operator and
    independently specified opaque orientation current.
    Every positive ambient dimension is
    retained; the one-dimensional hypotheses
    are handled by their original
    topological impossibility. *)
Theorem gauss_green_actual_current_identity :
  @current_boundary R h2 n j Full hFull E = P.
Proof.
exact: (@submanifold_orientation_current_unique R h2 n j Full hFull
  B zeta (@current_boundary R h2 n j Full hFull E) P hLaws.2
  (@SubmanifoldOrientationCurrent.laws R h2 n j Full hFull
    B zeta (fun _ _ => Logic.I) hB hFinite hLaws.1)).
Qed.

(** Source for [gauss_green_original_boundary_action]:
    every original compact smooth test
    has the exact oriented Hausdorff
    integral on B, the integral
    form of the Gauss–Green identity
    in 4.1.31, p. 391. *)
Theorem gauss_green_original_boundary_action :
  @is_submanifold_orientation_current R h2 n j Full hFull B zeta
    (@current_boundary R h2 n j Full hFull E).
Proof. exact hLaws.2. Qed.
End ActualGaussGreenCurrentIdentity.
