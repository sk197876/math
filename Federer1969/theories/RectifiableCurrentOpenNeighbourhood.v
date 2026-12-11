(** Federer (1969), 4.1.29, p. 386, compact-retract argument:
    restrict an original rectifiable current to an open neighbourhood
    of its original compact index. Each defining image witness is
    restricted on a source neighbourhood of its actual compact chain.
    The original integral polyhedral source and globally Lipschitz
    map are retained. Mass nonincrease transfers the approximation.
    This supporting law covers every natural degree, including signed
    integral zero-currents; it uses no unsigned chart representation. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic MetricLocalLipschitzComposition
  SmoothCompactSet CurrentSpaces CurrentSupportGeometry CurrentOpenRestriction
  CurrentOpenRestrictionMass CurrentLipschitzCompactImage CurrentApproximationOpenRestriction
  FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzSourceNeighbourhood
  CurrentFlatLipschitzTargetNeighbourhood CurrentFlatLipschitzProofIndependence
  PolyhedralCurrentAlgebra PolyhedralCurrentFlat PolyhedralNormal PolyhedralOpenRestriction
  RectifiableCurrentApproximationUP LipschitzSourceCompactRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RectifiableOpenNeighbourhood.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variables U W : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Hypothesis hWU : forall x, W x -> U x.
Variable K : smooth_compact_set hNX U.
Hypothesis hKW : smooth_compact_carrier K `<=` W.
Local Notation KW := (@current_compact_index_in_open R n U W K hKW).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation restriction := (@current_open_restriction R h2 n m W U hW hU hWU).

(** Source for [rectifiable_image_approximant_open_neighbourhood]:
    the original defining image witnesses remain valid on an open
    neighbourhood of their original compact index, supporting the
    retraction argument of 4.1.29, p. 386. Only a source
    neighbourhood is shrunk; its source dimension and integer chain
    and the original compact carrier are unchanged. *)
Theorem rectifiable_image_approximant_open_neighbourhood (Q : C) :
  @is_rectifiable_image_approximant R h2 n m U hU K Q ->
  @is_rectifiable_image_approximant R h2 n m W hW KW (restriction Q).
Proof.
move=> [d [Z [hZ [A [f [hFImage [hFLip [P [hP [hAK hValue]]]]]]]]]].
have hIdLip : @is_metric_lipschitz R XT XT W (fun x : X => x).
  exists 1; split; first exact: (@ltr01 R).
  split; first exact: (@ler01 R).
  by move=> x y hx hy; rewrite mul1r.
have hAW : forall x, smooth_compact_carrier A x -> W (f x).
  move=> x hx; exact: (@hKW (f x) (hAK x hx)).
have [B [hB [hAB [hBZ [hFW hLipB]]]]] :=
  @lipschitz_source_compact_neighbourhood_restriction R d n n
    Z hZ A W hW f (fun x : X => x) hFLip hIdLip hAW.
pose AB := @current_compact_index_in_open R d Z B A hAB.
pose P' := @current_open_restriction R h2 d m B Z hB hZ hBZ P.
pose hP' := @integral_polyhedral_current_open_restriction R h2 d m
  Z B hZ hB hBZ A hAB P hP.
exists d,B,hB,AB,f,hFW,hLipB,P',hP'; split.
- move=> x hx; exact: (@hAK x hx).
pose hFLocal := metric_lipschitz_is_local hFLip.
pose hPFlat : @is_flat_current R h2 d m Z hZ P :=
  ex_intro _ A (@integral_polyhedral_current_flat_supported R h2 d m Z hZ A P hP).
pose hP'Flat : @is_flat_current R h2 d m B hB P' :=
  ex_intro _ AB (@integral_polyhedral_current_flat_supported R h2 d m B hB AB P' hP').
have hSupport : @current_support R h2 d Z hZ m P `<=` B.
  move=> x hx; apply: (@hAB x).
  exact: ((@integral_polyhedral_current_normal_support R h2 d m Z hZ A P hP).2 x hx).
have hSource := @current_flat_lipschitz_pushforward_open_restriction R h2 d n m
  Z B U hZ hB hU hBZ f hFImage hFLocal P hPFlat hSupport hP'Flat.
pose hFImageB := fun x (hx : B x) => @hFImage x (@hBZ x hx).
pose hFLocalB := @metric_local_lipschitz_domain_restriction R
  (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R d))) XT
  Z B f hBZ hFLocal.
have hTarget := @current_flat_lipschitz_target_neighbourhood_restriction R h2 d n m
  B W U hB hW hU f hFW hFImageB hWU hFLocalB P' hP'Flat.
rewrite -hValue /polyhedral_lipschitz_image.
apply: esym.
apply: (eq_trans (congr1 restriction hSource)).
apply: (eq_trans hTarget).
exact: current_flat_lipschitz_pushforward_data_independent.
Qed.

(** Source for [rectifiable_current_open_neighbourhood]:
    the original mass-approximation definition restricts to the same
    compact K on every open neighbourhood of K, supporting
    4.1.29, p. 386. The error is bounded by the
    original mass of T-Q; no new finite-mass premise is assumed. *)
Theorem rectifiable_current_open_neighbourhood (T : C) :
  @is_rectifiable_current_supported_in R h2 n m U hU K T ->
  @is_rectifiable_current_supported_in R h2 n m W hW KW (restriction T).
Proof.
move=> hT epsilon hEpsilon.
have [Q [hApprox hError]] := hT epsilon hEpsilon.
exists (restriction Q); split.
- exact: rectifiable_image_approximant_open_neighbourhood hApprox.
- have hMass := @current_open_restriction_mass_bound R h2 n m W U hW hU hWU (T-Q).
  rewrite (Bilinear.linB (hom_linear restriction)) in hMass.
  exact: (le_lt_trans hMass hError).
Qed.
End RectifiableOpenNeighbourhood.
