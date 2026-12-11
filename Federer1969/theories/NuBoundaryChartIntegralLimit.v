(** Federer (1969), 4.2.17(2), pp. 414–415, and 4.2.26, p. 424.
    A weakly convergent sequence in an ordinary compact integral
    normal-mass sublevel converges in the modular flat size. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet LipschitzNeighbourhoodRetractUP
  CurrentSpaces CurrentFlatNorm CurrentFlatSequenceLimitUP
  CurrentWeakSequenceLimit CurrentFlatSequenceLimits IntegralFlatSequenceLimitUP
  NormalCurrentsUP IntegralCurrentClassesUP IntegralFlatSizeSealed
  IntegralFlatSizeComparison FlatCompactnessStatement FlatCompactnessTheorem
  FlatCompactnessCorollary FlatChainsModNuSize.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryChartIntegralLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable D : smooth_compact_set hNX Full.
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation I := (@is_integral_current_supported_in R h2 n Full hFull m D).
Local Notation N := (@current_normal_mass R h2 n Full hFull m).
Local Notation Fnu := (@nu_flat_size R h2 n Full hFull D nu m).
Local Notation F := (@current_flat_norm R h2 n m Full hFull D).
Local Notation Weak := (@is_current_weak_sequence_limit R h2 n m Full hFull).

(** Source for [nu_boundary_chart_integral_limit]: compactness of the
    ordinary integral sublevel in Federer 4.2.17(2), pp. 414–415,
    gives integral-flat convergence along a further subsequence.
    Its weak limit is forced, and modular flat size is bounded
    by integral flat size by 4.2.26, pp. 423–424. This is used
    on the integral approximations in the modular chart step. *)
Lemma nu_boundary_chart_integral_limit (c : R) (u : nat -> C) (P : C) :
  @is_metric_lipschitz_neighbourhood_retract R XT Full
    (smooth_compact_carrier D) -> 0 <= c ->
  (forall i, I (u i) /\ (N (u i) <= c%:E)%E) -> Weak u P ->
  forall e : R, 0 < e -> exists N0, forall i, (N0 <= i)%N ->
    (Fnu (P - u i) < e%:E)%E.
Proof.
move=> hRet hc hU hWeak e he.
apply: contrapT => hNo.
have hBad k : exists i, (k <= i)%N /\ (e%:E <= Fnu (P - u i))%E.
  apply: contrapT=> hNot; apply: hNo; exists k=> i hi.
  rewrite ltNge; apply/negP=> hFar; apply: hNot.
  by exists i.
have [q hQ] := choice hBad.
have [s [V [hS hV hLim]]] := @federer_4_2_17_2_sequence R h2 n m D c
  hRet hc (fun i => u (q i)) (fun i => hU (q i)).
pose phi i := q (s i).
have hPhi i : (i <= phi i)%N :=
  leq_trans (flat_compactness_increasing_ge hS i) (hQ (s i)).1.
have hVFlat : @is_current_flat_sequence_limit R h2 n m Full hFull D
    (fun i => u (phi i)) V.
  move=> d hd; have [N0 hN] := hLim d hd.
  exists N0=> i hi; have [hD hDSize] := hN i hi.
  apply: le_lt_trans (ordinary_flat_le_integral_flat_size hD
    (IntegralFlatSize.laws R h2 n m Full hFull D _ hD)) _.
  by rewrite lte_fin.
have hPWeak : Weak (fun i => u (phi i)) P.
  move=> test d hd; have [N0 hN] := hWeak test d hd.
  exists N0=> i hi; exact: hN (phi i) (leq_trans hi (hPhi i)).
have hVWeak := current_flat_sequence_limit_weak hVFlat.
have eVP : V = P := current_weak_sequence_limit_unique hVWeak hPWeak.
have [N0 hN] := hLim e he.
have [hD hDSize] := hN N0 (leqnn N0).
have hSmall : (Fnu (V - u (phi N0)) < e%:E)%E.
  apply: le_lt_trans (nu_flat_size_le_integral_flat nu hD) _.
  by rewrite lte_fin.
by move: hSmall; rewrite eVP /phi ltNge (hQ (s N0)).2.
Qed.
End NuBoundaryChartIntegralLimit.
