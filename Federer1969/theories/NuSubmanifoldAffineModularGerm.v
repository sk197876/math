(** Federer (1969), 4.2.26, pp. 425, 432. A modularly
    supported affine germ has a rectifiable representative
    there without a finite modular mass premise. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import IntegralCurrentUnionInclusions
  GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  NormBoundedLinearTopology HilbertFormCompactness FiniteCoordinates
  FiniteNormEquivalence NormClassZeroTopology NormRegularity
  NormRegularityOperations MetricClosedBalls CurrentSpaces
  CurrentOpenIdentitySmooth
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  AffineSubspaceSpace AffinePlaneNonexpandingSection EuclideanAffineSmooth
  LipschitzUP LipschitzBasic CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic FlatChainsModNuCongruence
  FlatChainsModNuRepresentative FlatChainsModNuSliceLimit FlatChainsModNuSplit
  NuDeformationMassZero NuBoundaryChartPush NuBoundaryChartFixedAll
  NuSubmanifoldProjectionCutoff NuSubmanifoldAffineRectifiableGerm
  NuSubmanifoldModularSupportLocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldAffineModularGerm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d :=
  (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hNX d)).
Local Notation Full d := (@setT (X d)).
Local Notation hFull d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (NX d) x).
Local Notation C := (@current_space R h2 n (Full n) (hFull n) m).
Local Notation GIF := (@is_integral_flat_current R h2 n (Full n) (hFull n) m).
Local Notation Rect := (@is_rectifiable_current R h2 n (Full n) (hFull n) m).
Local Notation spt := (@current_support R h2 n (Full n) (hFull n) m).
Local Notation sptNu := (@nu_support R h2 n (Full n) (hFull n) nu m).
Local Notation Cong := (@nu_congruent R h2 n (Full n) (hFull n) nu m).
Local Notation img f := (fun (x : X n) (_ : True) => (Logic.I : Full n (f x))).
Local Notation Push f hf :=
  (@CurrentFlatLipschitzPushforward.value R h2 n n m
    (Full n) (Full n) (hFull n) (hFull n) f (img (f%function)) hf).

(** Source for [nu_submanifold_affine_modular_germ]: apply the
    neighbourhood representative theorem on p. 425 and project
    onto the plane near the base point while fixing the modular
    support. The resulting ordinary affine germ is rectifiable
    by 4.2.27, p. 432. *)
Theorem nu_submanifold_affine_modular_germ (T : C) (a : X n)
    (r : R) (A : set (XT n)) :
  GIF T -> 0 < r -> @is_affine_subspace_dim R (X n) m A ->
  (forall x, NX n (x - a) <= r -> sptNu T x -> A x) ->
  exists S : C, Rect S /\ ~ sptNu (T - S) a.
Proof.
move=> hTI hr hA hSup.
have [f [g [hFA [hGA [hgf [hRange _]]]]]] :=
  @affine_plane_nonexpanding_section_exists R n m A hA.
pose pi x := f (g x).
have hPiA x : A (pi x) := (hRange _).1 (ex_intro _ (g x) erefl).
have hFixA x (hx : A x) : pi x = x.
  by have [y <-] := (hRange x).2 hx; rewrite /pi hgf.
have hPi : norm_class_all_orders (hNX n) (hNX n) (Full n) pi.
  move=> k.
  exact: (norm_class_compose_on (fun _ _ => I)
    (@euclidean_affine_map_smooth R n m (Full n) (hFull n) g hGA k)
    (@euclidean_affine_map_smooth R m n (Full m) (hFull m) f hFA k)).
have [F [hFL [hFar [hNear [hFixed hDist]]]]] :=
  @nu_submanifold_projection_cutoff R n pi a r hr hPi.
pose hFL0 := metric_lipschitz_is_local hFL.
pose W : set (XT n) := [set x | NX n (x - a) < r / 4].
pose V0 : set (XT n) := [set x | r < NX n (x - a)].
pose V1 : set (XT n) := [set x | NX n (pi x - x) < r / 4].
pose V := V0 `|` V1.
have hW : open W.
  have -> : W = [set x : XT n | mdist (a : XT n) x < r / 4].
    apply: funext=> x; apply: propext.
    change (NX n (x-a) < r / 4 <-> NX n (a-x) < r / 4).
    by rewrite (@real_seminorm_subtract R (X n) (NX n) (hNX n).1 a x).
  exact: metric_open_ball_open.
have hV0 : open V0.
  have -> : V0 = ~` [set x : XT n | NX n (x - a) <= r].
    apply: funext=> x; apply: propext.
    change (r < NX n (x-a) <-> ~ NX n (x-a) <= r).
    rewrite ltNge.
    split; first by move/negP.
    by move=> hx; apply/negP.
  apply: closed_openC; apply: compact_closed.
    exact: (@metric_hausdorff R (XT n)).
  exact: (@finite_norm_closed_ball_compact R (X n) n
    (@coordinate_basis R n) (@coordinate_basisP R n) (NX n) (hNX n) a r).
have hV1 : open V1.
  pose d x := pi x - x.
  have hD := norm_class_subtract (hPi 0%N)
    (@current_open_identity_smooth R n (Full n) (hFull n) 0%N).
  have hCont : continuous (fun x : XT n => (d x : XT n)).
    move=> x; exact: (@norm_class_zero_continuous_at R (X n) (X n)
      (NX n) (NX n) (hNX n) (hNX n) (Full n) d x
      (norm_class_continuous hD) I).
  pose z : X n := 0.
  have -> : V1 = d @^-1` [set x : XT n | mdist (z : XT n) x < r / 4].
    apply: funext=> x; apply: propext.
    change (NX n (pi x - x) < r / 4 <-> NX n (z - d x) < r / 4).
    by rewrite /z sub0r inner_normN.
  exact: ((@continuousP (XT n) (XT n) d).1 hCont _ (metric_open_ball_open _ _)).
have hV : open V := openU hV0 hV1.
have hInside x (hx : sptNu T x) : norm_domain_interior (NX n) V x.
  apply: (norm_domain_interior_neighbourhood (hNX n) V x).2.
  apply: hV.
  case: (leP (NX n (x - a)) r) => hxr; last by left.
  right; rewrite /V1 /= (hFixA x (hSup x hxr hx)) subrr inner_norm0.
  by rewrite divr_gt0 ?ltr0n.
have [Q [hQI [hTQ hQS]]] :=
  @federer_4_2_26_neighbourhood_representative R h2 n (Full n) (hFull n)
    nu m T V hTI hInside.
have hFix x (hx : sptNu T x) : F x = x.
  case: (leP (NX n (x - a)) r) => hxr; last exact: hFar x (ltW hxr).
  exact: hFixed x (hFixA x (hSup x hxr hx)).
have hTF := integral_flat_current_is_flat hTI.
have hQF := integral_flat_current_is_flat hQI.
pose U := Push F hFL0 Q hQF.
have hUI := @nu_boundary_chart_push_integral_flat R h2 n n F hFL0
  m Q hQF hQI.
have hUT : Cong U T.
  have hc := @nu_boundary_chart_push_congruent R h2 n n nu F hFL0 m
    Q T hQF hTF hQI hTI (nu_congruent_sym hTQ).
  exact: nu_congruent_trans hc (@nu_boundary_chart_modular_support_agreement_all
    R h2 n nu m F hFL0 T hTF hFL hTI hFix).
have hUA : spt U `&` W `<=` A.
  move=> y [hy hw].
  have [x hx ex] := @current_flat_lipschitz_pushforward_support R h2 n n m
    (Full n) (Full n) (hFull n) (hFull n) F (img F) hFL0 Q hQF y hy.
  have hY : NX n (F x - a) < r / 4 by rewrite ex.
  have hClose : NX n (x - a) <= r.
    rewrite leNgt; apply/negP=> hBad.
    rewrite (hFar x (ltW hBad)) in hY.
    have hr4 : r / 4 <= r by rewrite ler_pdivrMr ?ltr0n //; lra.
    by have := lt_trans (lt_le_trans hY hr4) hBad; rewrite ltxx.
  have hDev : NX n (pi x - x) < r / 4.
    have [hBad|hGood] := hQS x hx; last exact hGood.
    by have := lt_le_trans hBad hClose; rewrite ltxx.
  have hTri := @real_seminorm_triangle R (X n) (NX n) (hNX n).1
    (x - F x) (F x - a).
  rewrite addrA subrK (@real_seminorm_subtract R (X n) (NX n) (hNX n).1
    x (F x)) in hTri.
  have hStep := hDist x.
  have hxHalf : NX n (x - a) <= r / 2 by lra.
  by rewrite -ex (hNear x hxHalf); exact: hPiA.
have ha : W a by rewrite /W /= subrr inner_norm0 divr_gt0 ?ltr0n.
have [S [hSR hNo]] := @nu_submanifold_affine_rectifiable_germ R h2 n m
  U a W A hUI hW ha hA hUA.
exists S; split; first exact hSR.
have hUS := nu_gif_sub hUI (rectifiable_current_is_integral_flat hSR).
have hSS := @nu_deformation_congruent_refl R h2 n (Full n) (hFull n) nu m S.
have hDiff := @nu_congruent_sub R h2 n (Full n) (hFull n) nu m
  T U S S (nu_congruent_sym hUT) hSS.
rewrite (nu_submanifold_modular_support_congruent hDiff) => hx.
exact: hNo (@federer_4_2_26_support_subset R h2 n (Full n) (hFull n)
  nu m (U - S) hUS a hx).
Qed.
End NuSubmanifoldAffineModularGerm.
