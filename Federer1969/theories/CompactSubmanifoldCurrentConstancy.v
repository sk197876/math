(** Federer (1969), 4.1.31, p. 391:
    apply the component theorem to a
    nonzero locally flat closed current
    supported in a connected compact
    submanifold. Compactness gives the actual
    whole-domain orientation current. The two
    support inclusions make its scalar
    comparison a global equality. This
    is the constancy step before determining
    the Gauss–Green coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentBoundary CurrentSupportGeometry
  CurrentSupportExtensionality SmoothCompactSet FlatCurrentsUP EuclideanSubmanifoldUP
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentSealed
  RelativelyClosedSubmanifoldSubsetFinite SubmanifoldComponentConstancyUP
  SubmanifoldComponentLocalConstancy SubmanifoldOrientedGermSupport
  SubmanifoldOrientationCompactSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactSubmanifoldConstancy.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable B : set X.
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Hypothesis hCompact : @compact XT B.
Hypothesis hConnected : @connected XT B.
Variable T : @current_space R h2 n U hU m.
Hypothesis hLocal : @is_locally_flat_current R h2 n m U hU T.
Hypothesis hSupport : @current_support R h2 n U hU m T `<=` B.
Hypothesis hBoundaryZero : @current_boundary R h2 n j U hU T = 0.
Hypothesis hNonzero : T != 0.

(** Source for [connected_submanifold_supported_current_constancy]:
    Federer (1969), 4.1.31(2), pp. 389–391. Apply component
    constancy to a connected manifold carrying a nonzero closed
    locally flat current. The whole manifold belongs to the support,
    and one positive coefficient gives the local current comparisons.
    Gauss–Green uses both conclusions on the boundary. *)
Theorem connected_submanifold_supported_current_constancy :
  exists r : R, exists zeta : set_type (B : set XT) ->
    real_norm_metric_space (@current_vector_mass_real_norm R h2 n m),
    0 < r /\ @is_submanifold_orienting_field R h2 n m B zeta /\
    (B `<=` @current_support R h2 n U hU m T) /\
    @is_submanifold_oriented_current_germ R h2 n m U hU B zeta T r.
Proof.
have hSome : exists x : X, @current_support R h2 n U hU m T x.
  apply: contrapT=>hNone.
  have hEmpty : @current_support R h2 n U hU m T `<=` set0.
    move=>x hx; exfalso; apply: hNone; by exists x.
  have hZero : T = 0 := (@current_empty_support_iff_zero R h2 n m U hU T).1 hEmpty.
  exact: (negP hNonzero (introT eqP hZero)).
have [a haSupport] := hSome.
have haB : B a := @hSupport a haSupport.
have hComponent : @connected_component XT B a = B :=
  @connected_component_id XT B a haB hConnected.
have hExtraneous : @closed (subspace (U : set XT))
    (@current_support R h2 n U hU m T `\` B).
  have hEmpty : @current_support R h2 n U hU m T `\` B = set0.
    apply/seteqP; split.
    - move=>x hx; exact: hx.2 (@hSupport x hx.1).
    - by move=>x hx.
  rewrite hEmpty; exact: closed0.
have hBoundary : @current_support R h2 n U hU j
    (@current_boundary R h2 n j U hU T) `<=` U `\` B.
  rewrite hBoundaryZero; move=>x hx.
  have hZero := @current_support_zero_subset R h2 n j U hU
    (@smooth_compact_empty R X NX hNX U).
  exact: False_ind _ (@hZero x hx).
have hMeet : exists x : X,
    @connected_component XT B a x /\ @current_support R h2 n U hU m T x.
  exists a; split; last exact haSupport.
  exact: connected_component_refl haB.
have hResult := @submanifold_component_positive_constancy R h2 n j U hU B
  hBU hB a T hLocal hExtraneous hBoundary hMeet.
rewrite hComponent in hResult.
exact hResult.
Qed.

(** Source for [compact_submanifold_supported_current_constancy]:
    the actual equality T=r(H^m restricted
    to B) wedge zeta used in
    the Gauss–Green proof, 4.1.31,
    p. 391. All Hausdorff finiteness
    needed to construct the orientation
    current follows from the compact
    class-one manifold B. No mass
    or normality of T is assumed. *)
Theorem compact_submanifold_supported_current_constancy :
  exists r : R,
  exists zeta : set_type (B : set XT)->
    real_norm_metric_space (@current_vector_mass_real_norm R h2 n m),
  exists P : @current_space R h2 n U hU m,
    0 < r /\ @is_submanifold_orienting_field R h2 n m B zeta /\
    @is_submanifold_orientation_current R h2 n m U hU B zeta P /\ T = r*:P.
Proof.
have [r [zeta [hR [hZeta [_ hGerm]]]]] :=
  connected_submanifold_supported_current_constancy.
have hClosed : @closed XT B := compact_closed (@metric_hausdorff R XT) hCompact.
have hRelative : @closed (subspace (U : set XT)) B.
  apply/closed_subspaceP; exists B; [exact hClosed|reflexivity].
have hFinite := @relatively_closed_submanifold_subset_compact_finite R n m B B U
  hB (fun _ hx=>hx) hRelative.
pose P := @SubmanifoldOrientationCurrent.value R h2 n m U hU B zeta hBU hB hFinite hZeta.
have hP := @SubmanifoldOrientationCurrent.laws R h2 n m U hU B zeta hBU hB hFinite hZeta.
have hExclude := (@submanifold_oriented_germ_support_iff R h2 n m U hU B hBU hB
  zeta hZeta T P hP r).1 hGerm.
pose K := @Build_smooth_compact_set R X NX hNX U B hBU hCompact.
have hPSupport := @submanifold_orientation_current_compact_support R h2 n m
  U hU B zeta P hP K (fun _ hx=>hx).
have hCommon := @current_support_linear_subset R h2 n m U hU K (-r) P T hPSupport hSupport.
have hAlgebra : T-r*:P = (-r)*:P+T by rewrite scaleNr addrC.
rewrite -hAlgebra in hCommon.
have hDifferenceEmpty : @current_support R h2 n U hU m (T-r*:P) `<=` set0.
  move=>x hx; exact: (hExclude x hx).2 (@hCommon x hx).
have hDifference := (@current_empty_support_iff_zero R h2 n m U hU (T-r*:P)).1
  hDifferenceEmpty.
have hEqual : T = r*:P.
  apply/eqP; rewrite -subr_eq0; exact/eqP.
exists r,zeta,P; split; first exact hR.
split; first exact hZeta.
split; [exact hP|exact hEqual].
Qed.
End CompactSubmanifoldConstancy.
