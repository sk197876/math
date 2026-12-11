(** Federer (1969), 4.1.31(2), p.389:
    the original compact scalar localisation
    is flat, has support in the
    manifold patch, and has boundary outside
    its open plateau. Local flatness is
    used with this actual scalar test;
    no finite mass is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms AlternatingZero CurrentCoefficientNorms CurrentSpaces
  CurrentBoundary CurrentBoundarySupport CurrentContraction CurrentContractionSupport
  CurrentTestContractionSupport CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentScalarPlateau CurrentTestFormProduct SmoothTestSpaces
  FlatCurrentsUP CurrentBoundaryOpenAgreement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section ScalarLocalConstancyCutoff.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Variable B : set X.
Variable T : @current_space R h2 n U hU m.
Variable gamma : @current_test_space R h2 n U hU 0%N.
Local Notation hE0 := (@current_smooth_space_laws R h2 n U hU 0%N).
Local Notation inc := (smooth_test_inclusion hE0).
Local Notation S := (@current_contraction R h2 n 0%N m U hU (inc gamma) T).
Local Notation bd := (@current_boundary R h2 n j U hU).
Local Notation support := (@current_support R h2 n U hU m).
Local Notation boundary_support := (@current_support R h2 n U hU j).

(** Source for [current_scalar_local_constancy_cutoff]:
    all support assertions preceding the
    coordinate pushforward in 4.1.31(2), p.389.
    C is the chosen chart patch and
    W is the scalar's original open
    plateau. The compact multiplier is actual. *)
Theorem current_scalar_local_constancy_cutoff (C W : set X) :
  @is_locally_flat_current R h2 n m U hU T ->
  boundary_support (bd T) `<=` U `\` B ->
  (forall x,C x -> support T x -> B x) ->
  @current_test_support R h2 n 0%N U hU gamma `<=` C ->
  @open (real_norm_metric_space hNX) W ->
  (forall x,W x -> @current_test_value R h2 n U hU 0%N gamma x=@zero_form R X R^o 1) ->
  @is_flat_current R h2 n m U hU S /\
  support S `<=` B `&` C /\
  boundary_support (bd S) `<=` (B `&` C) `\` W /\
  forall phi : @current_test_space R h2 n U hU m,
    @current_test_support R h2 n m U hU phi `<=` W ->
    @current_value R h2 n U hU m S phi=@current_value R h2 n U hU m T phi.
Proof.
move=> hLocal hBoundary hManifold hGamma hW hOne.
have hSupport : support S `<=` B `&` C.
  move=> x hx.
  have hTx := @current_contraction_support_subset R h2 n 0%N m U hU (inc gamma) T x hx.
  have hCx := @hGamma x (@current_contraction_test_support_subset R h2 n 0%N m
    U hU gamma T x hx).
  split; [exact: @hManifold x hCx hTx|exact: hCx].
have hAgree : forall phi : @current_test_space R h2 n U hU m,
    @current_test_support R h2 n m U hU phi `<=` W ->
    @current_value R h2 n U hU m S phi=@current_value R h2 n U hU m T phi.
  move=> phi hPhi; rewrite current_contraction_evaluation.
  have hScalar : forall x,W x ->
      @current_smooth_value R h2 n U hU 0%N (inc gamma) x=@zero_form R X R^o 1.
    exact: hOne.
  by rewrite (@current_scalar_test_local_plateau R h2 n m U hU W
    (inc gamma) hScalar phi hPhi).
have hBoundaryAway : boundary_support (bd S) `<=` (B `&` C) `\` W.
  have hDifference := @current_boundary_open_agreement R h2 n j U hU S T W hW hAgree.
  move=> x hx.
  have hBC := @hSupport x (@current_boundary_support_subset R h2 n j U hU S x hx).
  split; first exact: hBC.
  move=> hxW.
  have hSum : boundary_support ((1:R)*:(bd S-bd T)+bd T) x.
    by rewrite scale1r subrK.
  have hUnion := @current_support_linear_union R h2 n j U hU 1 (bd S-bd T) (bd T) x hSum.
  case: hUnion=> [hDiff|hOld].
  - exact: (@hDifference x hDiff).2 hxW.
  - exact: (@hBoundary x hOld).2 hBC.1.
split; first exact: hLocal gamma.
split; first exact: hSupport.
split; [exact: hBoundaryAway|exact: hAgree].
Qed.
End ScalarLocalConstancyCutoff.
