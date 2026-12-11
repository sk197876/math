(** Federer (1969), 4.1.31(2), pp.389–390:
    push the actual flat localisation into
    top coordinate degree, apply the preceding
    top-current constancy theorem, and recover
    through the original chart by support
    coincidence. No mass bound is used. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP CurrentSpaces CurrentSupportGeometry CurrentSupportAgreement
  CurrentBoundary CurrentBoundarySupport CurrentOpenConstantDensity
  FlatCurrentsUP CurrentLocallyFlatBoundary CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzPushforwardBoundary
  TopCurrentConstancy CurrentFlatCoordinateConstancyRecovery
  Bilinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section TopCoordinateConstancy.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Variables (U : set X) (Z : set Y).
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Hypothesis hZ : forall y,Z y->norm_domain_interior NY Z y.
Variables (f : X->Y) (g : Y->X).
Hypothesis hFImage : forall x,U x->Z (f x).
Hypothesis hGImage : forall y,Z y->U (g y).
Hypothesis hFLocal : @is_locally_metric_lipschitz R XT YT U f.
Hypothesis hGLocal : @is_locally_metric_lipschitz R YT XT Z g.
Variable T : @current_space R h2 n U hU m.
Hypothesis hFlatT : @is_flat_current R h2 n m U hU T.
Variable J : @current_space R h2 m Z hZ m.
Hypothesis hFlatJ : @is_flat_current R h2 m m Z hZ J.
Local Notation E := (@euclidean_fundamental_current_open R h2 m Z hZ).
Local Notation FT := (@CurrentFlatLipschitzPushforward.value R h2 n m m
  U Z hU hZ f hFImage hFLocal T hFlatT).
Local Notation GJ := (@CurrentFlatLipschitzPushforward.value R h2 m n m
  Z U hZ hU g hGImage hGLocal J hFlatJ).

(** Source for [current_flat_top_coordinate_constancy]:
    W is the actual scalar plateau.
    The reference J agrees with E^m
    on the connected coordinate neighbourhood D;
    its global behaviour may be compactly cut
    off. Only the support section is needed.
    See Federer 4.1.31(2), pp. 389–390. *)
Theorem current_flat_top_coordinate_constancy (D : set Y) (W : set X) :
  (forall x,@current_support R h2 n U hU m T x->g (f x)=x) ->
  (forall u v,Z u->Z v->g u=g v->u=v) ->
  @open YT D -> @connected YT D -> D `<=` Z ->
  (forall u,D u->W (g u)) ->
  @current_support R h2 n U hU j (@current_boundary R h2 n j U hU T)
    `<=` U `\` W ->
  (forall alpha : @current_test_space R h2 m Z hZ m,
    @current_test_support R h2 m m Z hZ alpha `<=` D ->
    @current_value R h2 m Z hZ m J alpha=
      @current_value R h2 m Z hZ m E alpha) ->
  exists c : R,@current_support R h2 n U hU m (T-c*:GJ)
    `<=` U `\` (g @` D).
Proof.
move=> hSection hInjective hD hConnected hDZ hDW hBoundary hReference.
pose hFlatBoundary := @flat_current_boundary R h2 n j U hU T hFlatT.
have hBoundaryCommutation := @current_flat_lipschitz_pushforward_boundary
  R h2 n m j U Z hU hZ f hFImage hFLocal T hFlatT hFlatBoundary.
have hBoundaryFT : @current_support R h2 m Z hZ j
    (@current_boundary R h2 m j Z hZ FT) `<=` Z `\` D.
  move=> u hu; split; first exact: hu.1.
  rewrite hBoundaryCommutation in hu.
  have [x hx hxu] := @current_flat_lipschitz_pushforward_support R h2 n m j
    U Z hU hZ f hFImage hFLocal
    (@current_boundary R h2 n j U hU T) hFlatBoundary u hu.
  have hSectionX := @hSection x
    (@current_boundary_support_subset R h2 n j U hU T x hx).
  move=> huD.
  have hxW : W x by rewrite -hSectionX hxu; exact: @hDW u huD.
  exact: (@hBoundary x hx).2 hxW.
have [c hConstancy] := @top_current_constancy R h2 j Z hZ FT D
  hD hConnected hDZ hBoundaryFT.
have hComparison : @current_support R h2 m Z hZ m (FT-c*:J) `<=` Z `\` D.
  apply: (@current_support_difference_agreement R h2 m m Z hZ FT (c*:J) D hD).
  move=> alpha hAlpha.
  have hZero := @current_test_disjoint_support_zero R h2 m m Z hZ
    (FT-c*:E) alpha
    (fun u hu hTest=>(@hConstancy u hu).2 (@hAlpha u hTest)).
  rewrite linearB linearZ in hZero.
  change (@current_value R h2 m Z hZ m FT alpha-
    c*@current_value R h2 m Z hZ m E alpha=0) in hZero.
  have hValue : @current_value R h2 m Z hZ m FT alpha=
      c*@current_value R h2 m Z hZ m E alpha.
    apply/eqP; rewrite -subr_eq0; exact/eqP.
  rewrite linearZ; change (@current_value R h2 m Z hZ m FT alpha=
    c*@current_value R h2 m Z hZ m J alpha).
  rewrite (hReference alpha hAlpha); exact: hValue.
exists c; exact: (@current_flat_coordinate_constancy_recovery R h2 n m m
  U Z hU hZ f g hFImage hGImage hFLocal hGLocal T hFlatT J hFlatJ c D
  hSection hInjective hDZ hComparison).
Qed.
End TopCoordinateConstancy.
