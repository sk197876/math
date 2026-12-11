(** Federer (1969), 4.2.15, p. 413, and 4.2.17, p. 415.
    Enforce a single compact index for the modular mass
    approximations by a nonexpanding ball retraction. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness SmoothCompactSet CurrentSpaces
  CurrentSupportGeometry FlatCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentMonotone
  RectifiableCurrentPushforward RectifiableCurrentApproximationUP
  IntegralCurrentUnionInclusions
  LipschitzUP LipschitzBasic MetricClosedBalls EuclideanClosedBallRetraction
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  BoundaryRectifiabilityLocalReplacement FlatCompactnessRetraction
  FlatChainsModNuMass NuBoundaryChartPush.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryChartBallApproximation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation GIF := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Flat := (@is_flat_current R h2 n m Full hFull).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation RectIn K :=
  (@is_rectifiable_current_supported_in R h2 n m Full hFull K).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu m).
Local Notation spt := (@current_support R h2 n Full hFull m).

(** Source for [nu_boundary_chart_ball_mass_approximation]: the
    approximation of Federer 4.2.15, p. 413, can use one compact
    carrier. Retract onto a ball containing the support of T as
    in 4.2.17, p. 415. The modular mass errors decrease by p. 430. *)
Theorem nu_boundary_chart_ball_mass_approximation (T : C) (r : R) :
  GIF T -> 0 < r ->
  spt T `<=` smooth_compact_carrier (@closed_ball_index R n 0 r) ->
  (forall eps : R, 0 < eps -> exists Q : C,
    Rect Q /\ (Mnu (T - Q) < eps%:E)%E) ->
  forall eps : R, 0 < eps -> exists Q : C,
    RectIn (@closed_ball_index R n 0 r) Q /\
    (Mnu (T - Q) < eps%:E)%E.
Proof.
move=> hTI hr hTK hApprox eps heps.
pose K := @closed_ball_index R n 0 r.
have [f [hRange [hFix hB]]] :=
  @euclidean_closed_ball_retraction_exists R n 0 r (ltW hr).
have hLip : @is_metric_lipschitz_bound R XT XT Full f 1.
  split; first exact: ler01.
  move=> x y _ _.
  change (is_true (NX (f x - f y) <= 1 * NX (x - y))).
  exact: hB.2 x y Logic.I Logic.I.
pose hLocal := metric_lipschitz_is_local (metric_lipschitz_of_bound hLip).
pose hImage (x : X) (_ : True) := (Logic.I : Full (f x)).
pose Push (V : C) (hV : Flat V) :=
  @CurrentFlatLipschitzPushforward.value R h2 n n m Full Full hFull hFull
    f hImage hLocal V hV.
have hTF : Flat T.
  have [L hL] := hTI; exists L.
  exact: integral_flat_current_is_flat_supported.
have hFixed x (hx : spt T x) : f x = x.
  apply: hFix.
  change (is_true (NX (0 - x) <= r)).
  rewrite (@real_seminorm_subtract R X NX hNX.1 0 x).
  exact: hTK x hx.
have eT := @flat_compactness_push_fixed R h2 n f hLocal m T hTF hFixed.
rewrite (@flat_compactness_push_value R h2 n f hLocal m T hTF) in eT.
have [Q [hQR hQMass]] := hApprox eps heps.
have hQF := (rectifiable_current_is_flat_finite_mass hQR).1.
have hQI := rectifiable_current_is_integral_flat hQR.
have [L hL] := hQR.
exists (Push Q hQF); split.
  pose D := @current_lipschitz_compact_image R n n Full Full hFull
    f hImage hLocal L.
  have hD : RectIn D (Push Q hQF).
    exact: (@rectifiable_current_lipschitz_pushforward R h2 n n m Full Full
      hFull hFull f hImage hLocal L Q hQF hL).
  have hDK : smooth_compact_carrier D `<=` smooth_compact_carrier K.
    rewrite current_lipschitz_compact_image_carrier.
    move=> y [x _ <-].
    have h := hRange x.
    change (is_true (NX (0 - f x) <= r)) in h.
    by rewrite (@real_seminorm_subtract R X NX hNX.1 0 (f x)) in h.
  exact: (@rectifiable_current_compact_monotone R h2 n Full hFull D K
    hDK m (Push Q hQF) hD).
have hMass := @nu_boundary_chart_push_difference_mass R h2 n n nu
  f hLocal m T Q hTF hQF 1 hTI hQI hLip.
by rewrite -/Push eT expr1n mul1e in hMass; exact: le_lt_trans hMass hQMass.
Qed.
End NuBoundaryChartBallApproximation.
