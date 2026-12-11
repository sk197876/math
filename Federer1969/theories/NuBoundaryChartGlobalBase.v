(** Federer (1969), 4.2.15, p. 413, and (4.2.16)^nu on
    p. 431. Compact chart approximations in modular mass
    give a genuine rectifiable representative. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet CurrentSpaces CurrentDomain
  CurrentSupportGeometry IntegralCurrentClassesUP MeasurePushforward
  RectifiableCurrentApproximationUP
  RectifiableCompactChartsUP BoundaryRectifiabilityLocalReplacement
  AdmissibleDeformationPushforward FlatChainsModNuCongruence
  FlatChainsModNuInterior FlatChainsModNuMass FlatChainsModNuSplit
  NuBoundaryChartCompactApproximation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryChartGlobalBase.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu j : nat.
Local Notation m := j.+1.
Local Notation X d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation Full d := (@setT (X d)).
Local Notation hFull d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (NX d) x).
Local Notation C := (@current_space R h2 n (Full n) (hFull n) m).
Local Notation GIF := (@is_integral_flat_current R h2 n (Full n) (hFull n) m).
Local Notation Rect := (@is_rectifiable_current R h2 n (Full n) (hFull n) m).
Local Notation Cong := (@nu_congruent R h2 n (Full n) (hFull n) nu m).
Local Notation Mnu := (@nu_mass R h2 n (Full n) (hFull n) nu m).
Local Notation Vnu := (@nu_variation R h2 n (Full n) (hFull n) nu m).
Local Notation spt := (@current_support R h2 n (Full n) (hFull n) m).
Local Notation B r := (@closed_ball_index R n 0 r).
Local Notation car := smooth_compact_carrier.
Local Notation Chart := (@is_uniform_compact_rectifiable_chart R m n 2).

Hypothesis hMassLift : forall (T : C) (r : R),
  GIF T -> (Mnu T < +oo)%E -> 0 < r ->
  (forall eps : R, 0 < eps -> exists Q : C,
    @is_rectifiable_current_supported_in R h2 n m (Full n) (hFull n)
      (B r) Q /\ (Mnu (T - Q) < eps%:E)%E) ->
  exists S : C, Rect S /\ Cong T S.

(** Source for [nu_boundary_chart_global_rectifiable_from_mass_limit]: finish
    the rectifiability step of Federer 4.2.15, p. 413, for
    the actual congruence classes of p. 431. Choose a compact
    ball around the support and take the rectifiable modular
    mass limit of the chart approximations. *)
Theorem nu_boundary_chart_global_rectifiable_from_mass_limit (T : C)
    (K : nat -> set (X m)) (psi : nat -> X m -> X n) :
  GIF T -> (Mnu T < +oo)%E ->
  (forall i, Chart (K i) (psi i)) ->
  measure_pushforward (@set_val _ _) (Vnu T)
    (~` \bigcup_i (psi i @` K i)) = 0%E ->
  exists S : C, Rect S /\ Cong T S.
Proof.
move=> hTI hMT hChart hNull.
have [J hJ] := hTI.
have [c hc] := @admissible_compact_norm_bound R n (car J)
  (smooth_compact_is_compact J).
pose r := `|c| + 1.
have hr : 0 < r := ltr_wpDl (normr_ge0 _) ltr01.
have hTK : spt T `<=` car (B r).
  move=> x hx; change (NX n (x - 0) <= r); rewrite subr0.
  have := hc x (@nu_flat_support_in R h2 n (Full n) (hFull n) J m T hJ x hx).
  have := ler_norm c; rewrite /r; lra.
have hApprox := @nu_boundary_chart_compact_mass_approximation
  R h2 n nu j T r K psi hTI hMT hr hTK hChart hNull.
exact: (@hMassLift T r hTI hMT hr hApprox).
Qed.
End NuBoundaryChartGlobalBase.
