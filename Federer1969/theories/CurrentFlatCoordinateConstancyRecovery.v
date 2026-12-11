(** Federer (1969), 4.1.31(2), pp.389–390:
    transfer a top-coordinate comparison back through
    the original chart. The section identity is
    required only on the actual current support;
    injectivity is required only on the chart's
    original source. No whole-space inverse is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP CurrentSpaces CurrentSupportGeometry FlatCurrentsUP
  FlatCurrentFinite CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatSupportSectionRecovery
  FlatCurrentUnion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section CoordinateConstancyRecovery.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R nu).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R nu)).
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
Variable J : @current_space R h2 nu Z hZ m.
Hypothesis hFlatJ : @is_flat_current R h2 nu m Z hZ J.
Local Notation FT := (@CurrentFlatLipschitzPushforward.value R h2 n nu m
  U Z hU hZ f hFImage hFLocal T hFlatT).
Local Notation hFlatFT := (proj1 (@CurrentFlatLipschitzPushforward.laws R h2 n nu m
  U Z hU hZ f hFImage hFLocal T hFlatT)).
Local Notation GJ := (@CurrentFlatLipschitzPushforward.value R h2 nu n m
  Z U hZ hU g hGImage hGLocal J hFlatJ).

(** Source for [current_flat_coordinate_constancy_recovery]:
    an actual comparison away from D in
    coordinate space becomes an actual comparison
    away from g(D), exactly the support
    recovery in the original proof. All
    currents retain their original flat membership.
    See Federer 4.1.31(2), pp. 389–390. *)
Theorem current_flat_coordinate_constancy_recovery c (D : set Y) :
  (forall x,@current_support R h2 n U hU m T x->g (f x)=x) ->
  (forall u v,Z u->Z v->g u=g v->u=v) ->
  D `<=` Z ->
  @current_support R h2 nu Z hZ m (FT-c*:J) `<=` Z `\` D ->
  @current_support R h2 n U hU m (T-c*:GJ) `<=` U `\` (g @` D).
Proof.
move=> hSection hInjective hDZ hComparison.
pose C := (-c)*:J+FT.
pose hFlatC := @flat_current_linear_combination R h2 nu m Z hZ
  (-c) J FT hFlatJ hFlatFT.
have hC : C=FT-c*:J by rewrite /C scaleNr addrC.
have hRecovery := @current_flat_support_section_recovery R h2 n nu m
  U Z hU hZ f g hFImage hGImage hFLocal hGLocal T hFlatT hSection.
have hLinear := @current_flat_lipschitz_pushforward_linear R h2 nu n m
  Z U hZ hU g hGImage hGLocal (-c) J FT hFlatJ hFlatFT.
have hPush : @CurrentFlatLipschitzPushforward.value R h2 nu n m
    Z U hZ hU g hGImage hGLocal C hFlatC=T-c*:GJ.
  apply: (eq_trans hLinear).
  by rewrite hRecovery scaleNr addrC.
move=> x hx; split; first exact: hx.1.
have hImage := @current_flat_lipschitz_pushforward_support R h2 nu n m
  Z U hZ hU g hGImage hGLocal C hFlatC.
have hIn : (g @` @current_support R h2 nu Z hZ m C) x.
  apply: (@hImage x); by rewrite hPush.
have [u hu hux] := hIn.
have hOutside : (Z `\` D) u.
  apply: (@hComparison u); by rewrite -hC.
move=> [v hv hvx].
have hEqual : u=v := @hInjective u v hOutside.1 (@hDZ v hv)
  (eq_trans hux (esym hvx)).
exact: hOutside.2 (eq_ind_r D hv hEqual).
Qed.
End CoordinateConstancyRecovery.
