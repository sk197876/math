(** Federer (1969), 4.1.31(2), p. 390:
    the class of original local triples
    contains a zero-coefficient triple at
    any point where the current vanishes
    on a neighbourhood. Apply the proved
    local existence theorem to the zero
    current on the manifold section, then
    use the original vanishing tests of T. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentEvaluation CurrentBoundary
  CurrentContraction CurrentSupportGeometry SmoothCompactSet SmoothTestSpaces
  FlatCurrentsUP FlatCurrentUnion EuclideanSubmanifoldUP SubmanifoldOpenRestriction
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldConstancyPatchUP SubmanifoldLocalConstancy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_vanishing_current_patch]:
    a zero-coefficient member of the
    original class Omega, supporting its
    positive-coefficient exclusion in 4.1.31(2),
    p. 390. No finite mass,
    normality, whole-manifold measure bound or
    representation of T is assumed. *)
Theorem submanifold_vanishing_current_patch
    (R : realType) (h2 : (1+1 : R) != 0) n j
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n)) (hBU : B `<=` U)
    (hB : @is_euclidean_submanifold R n j.+1 1 B)
    (T : @current_space R h2 n U hU j.+1)
    (V : set (R_n R n))
    (hV : @open (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) V)
    (hVU : V `<=` U)
    (hVanishing : forall phi : @current_test_space R h2 n U hU j.+1,
      @current_test_support R h2 n j.+1 U hU phi `<=` V ->
      @current_value R h2 n U hU j.+1 T phi = 0)
    b (hb : B b) (hbV : V b) :
  exists Q eta, @is_submanifold_constancy_patch R h2 n j U hU B T b Q 0 eta.
Proof.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose A := B `&` V.
have hA : @is_euclidean_submanifold R n j.+1 1 A :=
  @euclidean_submanifold_open_restriction R n j.+1 1 B V hB hV.
have hAU : A `<=` U by move=>x hx; exact: @hBU x hx.1.
pose Empty := @smooth_compact_empty R X NX hNX U.
have hZeroSupport d : @current_support R h2 n U hU d
    (0 : @current_space R h2 n U hU d) `<=` set0.
  exact: (@current_support_zero_subset R h2 n d U hU Empty).
have hLocalZero : @is_locally_flat_current R h2 n j.+1 U hU
    (0 : @current_space R h2 n U hU j.+1).
  move=>gamma; rewrite linear0.
  exact: (@flat_current_zero R h2 n j.+1 U hU).
have hExtraneousZero : @closed (subspace (U : set XT))
    (@current_support R h2 n U hU j.+1
      (0 : @current_space R h2 n U hU j.+1) `\` A).
  have hEmpty : @current_support R h2 n U hU j.+1
      (0 : @current_space R h2 n U hU j.+1) `\` A = set0.
    apply/seteqP; split.
    - move=>x hx; exact: (@hZeroSupport j.+1 x hx.1).
    - by move=>x hx.
  rewrite hEmpty; exact: closed0.
have hBoundaryZero : @current_support R h2 n U hU j
    (@current_boundary R h2 n j U hU 0) `<=` U `\` A.
  rewrite linear0; move=>x hx.
  exact: False_ind _ (@hZeroSupport j x hx).
have [Q [p [eta hPatch]]] := @submanifold_local_constancy_exists R h2 n j
  U hU A hAU hA 0 hLocalZero hExtraneousZero hBoundaryZero b (conj hb hbV).
have [W [hW [hWb [hWU [hAQ [P [hP hAgreement]]]]]]] :=
  submanifold_constancy_patch_test_germ hPatch.
pose O := V `&` W.
have hOpen : @open XT O := openI hV hW.
have hPoint : O b := conj hbV hWb.
have hOU : O `<=` U by move=>x hx; exact: @hWU x hx.2.
have hBQ : B `&` O = Q.
  rewrite -hAQ /A /O; apply/seteqP; split.
  - by move=>x [hxB [hxV hxW]]; split; [split|].
  - by move=>x [[hxB hxV] hxW]; split; last split.
have hQB : Q `<=` B.
  move=>x hx; rewrite -hBQ in hx; exact hx.1.
have hRelative : @open (subspace (B : set XT)) Q.
  apply/open_subspaceP; exists O; first exact hOpen.
  rewrite setIC hBQ; apply/seteqP; split.
  - move=>x hx; split; [exact hx|exact: @hQB x hx].
  - by move=>x hx; exact hx.1.
exists Q,eta; constructor.
- exact: submanifold_constancy_patch_point hPatch.
- exact hQB.
- exact hRelative.
- exact: submanifold_constancy_patch_connected hPatch.
- exact: Order.POrderTheory.lexx.
- exact: submanifold_constancy_patch_orientation hPatch.
- exists O; split; first exact hOpen.
  split; first exact hPoint.
  split; first exact hOU.
  split; first exact hBQ.
  exists P; split; first exact hP.
  move=>phi hPhi; rewrite mul0r.
  apply: (@hVanishing phi).
  move=>x hx; exact: (hPhi x hx).1.
Qed.
