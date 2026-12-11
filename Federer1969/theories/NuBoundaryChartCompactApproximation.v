(** Federer (1969), 4.2.15, pp. 412–413, and 4.2.26, pp. 425,
    428. Compact charts that cover modular variation provide
    rectifiable modular mass approximations in a fixed ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness SmoothCompactSet CurrentSpaces
  CurrentDomain IsotropyGroupTopology
  CurrentSupportGeometry FlatCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentInclusions RectifiableCurrentApproximationUP
  LipschitzUP LipschitzBasic NormMetricScaleContinuity TopologicalBorel
  MeasurePushforward
  RectifiableCompactChartsUP BoundaryRectifiabilityChartInverse
  BoundaryRectifiabilityChartImage BoundaryRectifiabilityApproximation
  BoundaryRectifiabilityLocalReplacement FlatChainsModNuCongruence
  FlatChainsModNuMass FlatChainsModNuSplit FlatChainsModNuPushforward
  FlatChainsModNuRepresentative CurrentFlatLipschitzPushforwardSealed
  NuBoundaryDensityClosedSupport
  NuBoundaryChartImage NuBoundaryChartFixed NuBoundaryChartApproximation
  NuBoundaryChartBallApproximation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryChartCompactApproximation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu j : nat.
Local Notation m := j.+1.
Local Notation X d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hNX d)).
Local Notation IT d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation Full d := (@setT (X d)).
Local Notation hFull d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (NX d) x).
Local Notation UT := (current_domain R n (Full n)).
Local Notation C := (@current_space R h2 n (Full n) (hFull n) m).
Local Notation Flat := (@is_flat_current R h2 n m (Full n) (hFull n)).
Local Notation GIF := (@is_integral_flat_current R h2 n (Full n) (hFull n) m).
Local Notation Rect := (@is_rectifiable_current R h2 n (Full n) (hFull n) m).
Local Notation Cong := (@nu_congruent R h2 n (Full n) (hFull n) nu m).
Local Notation Mnu := (@nu_mass R h2 n (Full n) (hFull n) nu m).
Local Notation Vnu := (@nu_variation R h2 n (Full n) (hFull n) nu m).
Local Notation spt := (@current_support R h2 n (Full n) (hFull n) m).
Local Notation B r := (@closed_ball_index R n 0 r).
Local Notation car := smooth_compact_carrier.
Local Notation Chart := (@is_uniform_compact_rectifiable_chart R m n 2).
Local Notation pre E := ([set x : UT | E (set_val x)]).

(** Source for [nu_boundary_chart_piece_lift]: Federer 4.2.15,
    p. 413, factors through a bi-Lipschitz chart to obtain a
    rectifiable current. In the modular setting the support
    property comes from p. 427 and the projection fixes the
    class by the modular support comparison. *)
Lemma nu_boundary_chart_piece_lift (K : set (X m)) (psi : X m -> X n)
    (W : C) : Chart K psi -> GIF W -> (Mnu W < +oo)%E ->
  Vnu W (~` pre (psi @` K)) = 0%E -> exists Q : C, Rect Q /\ Cong W Q.
Proof.
move=> hC hWI hMW hNull.
have [g [hG hInv]] := @chart_inverse_extension R m n K psi hC.
have hPs : @is_metric_lipschitz_bound R (XT m) (XT n) (Full m) psi 2 :=
  rectifiable_chart_global_bound hC.
have hGs : @is_metric_lipschitz_bound R (XT n) (XT m) (Full n) g 2 := hG.
pose hPsi := metric_lipschitz_of_bound hPs.
pose hGc := metric_lipschitz_of_bound hGs.
pose f x := psi (g x).
have hF : @is_metric_lipschitz R (XT n) (XT n) (Full n) f.
  apply: metric_lipschitz_of_bound.
  exact: metric_lipschitz_bound_compose hGs hPs.
pose hLocal := metric_lipschitz_is_local hF.
have hWF : Flat W by have [L hL] := hWI; exact: nu_flat_if_flat hL.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 n n m
  (Full n) (Full n) (hFull n) (hFull n) f (fun _ _ => Logic.I) hLocal W hWF.
exists Q; split.
  exact: (@nu_boundary_chart_image_rectifiable R h2 n m psi g
    hPsi hGc hLocal W hWF hWI).
apply: nu_congruent_sym.
apply: (@nu_boundary_chart_modular_support_agreement R h2 n nu j
  f hLocal W hWF hF hWI).
have hCpt : @compact (IT n) (psi @` K).
  apply: (@continuous_compact (IT m) (IT n) psi K _
    (rectifiable_chart_compact hC)).
  apply: continuous_subspaceT.
  apply: (@metric_fixed_lipschitz_continuous R (IT m) (IT n) psi 2 hPs.1).
  by move=> x y; exact: hPs.2 x y Logic.I Logic.I.
have hClosed : @closed (XT n) (psi @` K) :=
  compact_closed (@metric_hausdorff R (XT n)) (compact_inner_real hCpt).
have hS := @nu_boundary_density_modular_support_carrier R h2 n nu m W
  (psi @` K) hWI hMW hClosed hNull.
move=> x hx; have [y hy <-] := hS x hx.
by rewrite /f hInv.
Qed.

(** Source for [nu_boundary_chart_compact_mass_approximation]: the
    chart covering on pp. 412–413 of Federer 4.2.15 and the
    final mass approximation on p. 413. Finite chart prefixes
    give the modular approximations by p. 428, and a single
    closed ball contains their rectifiable representatives. *)
Theorem nu_boundary_chart_compact_mass_approximation (T : C) (r : R)
    (K : nat -> set (X m)) (psi : nat -> X m -> X n) :
  GIF T -> (Mnu T < +oo)%E -> 0 < r -> spt T `<=` car (B r) ->
  (forall i, Chart (K i) (psi i)) ->
  measure_pushforward (@set_val _ _) (Vnu T)
    (~` \bigcup_i (psi i @` K i)) = 0%E ->
  forall eps : R, 0 < eps -> exists Q : C,
    @is_rectifiable_current_supported_in R h2 n m (Full n) (hFull n)
      (B r) Q /\ (Mnu (T - Q) < eps%:E)%E.
Proof.
move=> hTI hMT hr hTK hChart hNull.
pose A i := pre (psi i @` K i).
have hBorel i : borel_set (A i).
  have hC := hChart i.
  have hB := rectifiable_chart_global_bound hC.
  have hCont : continuous (psi i : IT m -> IT n).
    apply: (@metric_fixed_lipschitz_continuous R (IT m) (IT n) (psi i) 2 hB.1).
    by move=> x y; exact: hB.2 x y Logic.I Logic.I.
  have hCpt := @continuous_compact (IT m) (IT n) (psi i) (K i)
    (continuous_subspaceT hCont) (rectifiable_chart_compact hC).
  have hClosed : @closed (XT n) (psi i @` K i) :=
    compact_closed (@metric_hausdorff R (XT n)) (compact_inner_real hCpt).
  apply: closed_borel_set.
  exact: ((continuous_closedP (fun x : UT => set_val x)).1
    (@set_type_val_continuous (XT n) (Full n)) _ hClosed).
have hLift i W hW hMW hV :=
  @nu_boundary_chart_piece_lift (K i) (psi i) W (hChart i) hW hMW hV.
have hANull : Vnu T (~` \bigcup_i A i) = 0%E.
  rewrite /measure_pushforward in hNull.
  rewrite -(hNull).
  congr (Vnu T _); apply/seteqP; by split=> x hx [i _ hi]; apply: hx; exists i.
have hApprox := @nu_boundary_chart_mass_approximation R h2 n nu m A
  hBorel hLift T hTI hMT hANull.
exact: (@nu_boundary_chart_ball_mass_approximation R h2 n nu m T r
  hTI hr hTK hApprox).
Qed.
End NuBoundaryChartCompactApproximation.
