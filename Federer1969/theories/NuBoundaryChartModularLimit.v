(** Federer (1969), 4.1.15, p. 372, and 4.2.26, pp. 424,
    426. Integral approximation in the modular flat size
    transfers the limit of smooth images to all integral
    flat currents in the original compact. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormRegularity NormOpenDomainLaws
  InnerNorm HilbertFormCompactness SmoothCompactSet LipschitzUP
  LipschitzNeighbourhoodRetractUP CurrentSpaces CurrentSupportGeometry
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentAlgebra CurrentFlatLipschitzPushforwardSealed
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuMassApprox
  FlatChainsModNuPushforward NuBoundaryChartPushFlatBound
  NuBoundaryChartSmoothLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryChartModularLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Flat := (@is_flat_current R h2 n m Full hFull).
Local Notation IF K :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull m K).
Local Notation Fnu K := (@nu_flat_size R h2 n Full hFull K nu m).
Local Notation car := smooth_compact_carrier.
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation Loc f := (@is_locally_metric_lipschitz R XT XT Full f).
Local Notation Bound f L := (@is_metric_lipschitz_bound R XT XT Full f L).
Local Notation img := (fun (x : X) (_ : True) => Logic.I).
Local Notation Push f hF := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  Full Full hFull hFull f img hF).

(** Source for [nu_boundary_chart_smooth_modular_limit]: approximate
    the input by an ordinary integral current in Federer 4.2.26,
    p. 426. The bound on p. 424 is uniform over the smooth family
    of 4.1.15, p. 372, so this one integral approximation suffices
    to prove the estimate at any chosen precision. *)
Theorem nu_boundary_chart_smooth_modular_limit (K D : Index)
    (f : X -> X) (hF : Loc f) (a : nat -> X -> X) (L : R)
    (hA : forall i, Loc (a i)) (W : C) (hWF : Flat W) :
  IF K W -> (forall x, spt W x -> norm_domain_interior NX (car K) x) ->
  @is_metric_lipschitz_neighbourhood_retract R XT Full (car D) ->
  1 <= L -> Bound f L ->
  (forall i, norm_class_all_orders hNX hNX Full (a i)) ->
  (forall i, Bound (a i) L) ->
  (forall i x, car K x -> car D (a i x)) ->
  (forall x, car K x -> norm_domain_interior NX (car D) (f x)) ->
  (forall eps : R, 0 < eps -> exists N0, forall i, (N0 <= i)%N ->
    forall x, car K x -> NX (a i x - f x) < eps) ->
  forall eps : R, 0 < eps -> exists N0, forall i, (N0 <= i)%N ->
    (Fnu D (Push f hF W hWF - Push (a i) (hA i) W hWF) < eps%:E)%E.
Proof.
move=> hWK hWIn hRet hL hLip hSmooth hLA hIm hInside hUniform e he.
pose c := L ^+ m.+1.
have hc : 0 <= c := exprn_ge0 _ hLip.1.
have he4 : 0 < e / 4 by rewrite divr_gt0 ?ltr0n.
have hc1 : 0 < c + 1 := ltr_wpDl hc ltr01.
pose d := (e / 4) / (c + 1).
have hd : 0 < d := divr_gt0 he4 hc1.
have hSmall : c * d < e / 4.
  rewrite /d mulrA (ltr_pdivrMr _ _ hc1) mulrDr mulr1.
  by rewrite [c * _]mulrC ltrDl.
have hWI : @is_integral_flat_current R h2 n Full hFull m W by exists K.
have [P [hPI [hWP _]]] := @nu_mass_approx_step R h2 n Full hFull nu K
  m W d hWI hWIn hd.
have hPK := rectifiable_current_is_integral_flat_supported
  (integral_current_is_rectifiable_supported hPI).
have hPF := nu_flat_if_flat hPK.
have hDiff : IF K (W - P) := integral_flat_current_subtract_supported hWK hPK.
have he2 : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [N0 hN] := @nu_boundary_chart_smooth_integral_limit R h2 n nu j K P
  hPI hPF D f hF a L hA hRet hSmooth hLA hIm hInside hUniform
  (e / 2) he2.
exists N0=> i hi.
have hIn x hx : car D (f x) := norm_domain_interior_member hNX (hInside x hx).
have hLeft := @nu_boundary_chart_push_flat_bound R h2 n nu m f hF K D
  W P hWF hPF L hL hLip hIn hDiff.
have hRight := @nu_boundary_chart_push_flat_bound R h2 n nu m (a i) (hA i)
  K D W P hWF hPF L hL (hLA i) (hIm i) hDiff.
pose A := Push f hF W hWF.
pose B := Push f hF P hPF.
pose C0 := Push (a i) (hA i) P hPF.
pose D0 := Push (a i) (hA i) W hWF.
change (Fnu D (A - D0) < e%:E)%E.
have -> : A - D0 = (A - B) + (B - C0) + -(D0 - C0).
  by rewrite [A - B + _]addrA subrK opprB addrA subrK.
apply: le_lt_trans (@nu_flat_size_add_any R h2 n Full hFull nu D m _ _) _.
rewrite nu_flat_size_opp.
apply: le_lt_trans (leeD (@nu_flat_size_add_any R h2 n Full hFull nu D m _ _)
  (lexx _)) _.
have hc0 : (0 <= c%:E)%E by rewrite lee_fin.
have hCD := lee_wpmul2l hc0 hWP.
apply: le_lt_trans (leeD (leeD (le_trans hLeft hCD) (ltW (hN i hi)))
  (le_trans hRight hCD)) _.
rewrite -EFinM -!EFinD lte_fin.
by lra.
Qed.
End NuBoundaryChartModularLimit.
