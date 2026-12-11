(** Federer (1969), 4.2.15, p. 413, and (4.2.16)^nu on
    p. 431. Compact chart approximations in modular mass
    give a genuine rectifiable representative. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet CurrentSpaces CurrentDomain
  IntegralCurrentClassesUP MeasurePushforward
  RectifiableCompactChartsUP BoundaryRectifiabilityLocalReplacement
  IntegralClosureBall FlatChainsModNuCongruence
  FlatChainsModNuMass FlatChainsModNuSplit
  NuBoundaryChartGlobalBase NuClosureMassLift.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryChartGlobal.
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
Local Notation B r := (@closed_ball_index R n 0 r).
Local Notation Chart := (@is_uniform_compact_rectifiable_chart R m n 2).

(** Source for [nu_boundary_chart_global_rectifiable]: finish
    the rectifiability step of Federer 4.2.15, p. 413, for
    the actual congruence classes of p. 431. Choose a compact
    ball around the support and take the rectifiable modular
    mass limit of the chart approximations. *)
Theorem nu_boundary_chart_global_rectifiable (T : C)
    (K : nat -> set (X m)) (psi : nat -> X m -> X n) :
  (0 < nu)%N -> GIF T -> (Mnu T < +oo)%E ->
  (forall i, Chart (K i) (psi i)) ->
  measure_pushforward (@set_val _ _) (Vnu T)
    (~` \bigcup_i (psi i @` K i)) = 0%E ->
  exists S : C, Rect S /\ Cong T S.
Proof.
move=> hNu.
apply: (@nu_boundary_chart_global_rectifiable_from_mass_limit R h2 n nu j _
  T K psi).
move=> U r hUI hMU hr hApprox.
have hRet := @integral_closure_ball_retract R n 0 r (ltW hr).
have [S [hS hUS]] := @nu_closure_rectifiable_mass_limit R h2 n nu m
  (B r) hRet hNu U hUI hMU hApprox.
by exists S; split; first exists (B r).
Qed.
End NuBoundaryChartGlobal.
