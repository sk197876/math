(** Federer (1969), 4.2.15, p. 413, and (4.2.16)^nu,
    p. 431. Sum balanced representatives of successive
    small differences in the ordinary mass-complete group. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet SmoothCompactNeighbourhoods
  CurrentSpaces CurrentMassSealed CurrentMassConvergenceUP
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentAlgebra
  IntegralCurrentMonotone
  RectifiableCurrentAlgebra RectifiableCurrentFiniteSums
  RectifiableCurrentMassSeries FlatChainsModNuCongruence
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuMassApprox
  FlatChainsModNuInterior
  FlatChainsModNuVariationNegate FlatChainsModNuSplit FlatChainsModNuRetract
  NonnegativeSum NonnegativeSeriesParity NonnegativeSumNatPrefix
  FiniteCoordinates FlatChainsModNuRepresentative
  NuRepresentativeMass NuClosureRepresentativeIndex
  RectifiableCurrentApproximationUP LipschitzNeighbourhoodRetractUP
  NuDeformationLimitFlat NuDeformationLimitAlgebra
  NuDeformationApproximationSupportSequence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuClosureMassLift.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation IF := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation IFIn K :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull m K).
Local Notation RectIn K :=
  (@is_rectifiable_current_supported_in R h2 n m Full hFull K).
Local Notation sptNu := (@nu_support R h2 n Full hFull nu m).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu m).
Local Notation Cong := (@nu_congruent R h2 n Full hFull nu m).
Local Notation Fnu J := (@nu_flat_size R h2 n Full hFull J nu m).
Local Notation q := (@nu_deformation_approximation_error R).
Variable K : Index.
Hypothesis hRet : @is_metric_lipschitz_neighbourhood_retract R XT Full (car K).
Hypothesis hNu : (0 < nu)%N.

(** Source for [nu_closure_small_difference_lift]: balancing the
    differences and applying the mass equality of Federer 4.2.26,
    p. 430 preserves the original compact in the series argument. *)
Local Lemma nu_closure_small_difference_lift (D : C) e :
  RectIn K D -> (Mnu D <= e%:E)%E ->
  exists V : C, RectIn K V /\ Fnu K (D - V) = 0%E /\ (M V <= e%:E)%E.
Proof.
move=> hD hM.
have hDF : IFIn K D := rectifiable_current_is_integral_flat_supported hD.
have hDQ : IF D by exists K.
have hFinite : (Mnu D < +oo)%E := le_lt_trans hM (ltry _).
have hSup : sptNu D `<=` car K.
  move=> x hx; apply: (@nu_flat_support_in R h2 n Full hFull K m D hDF).
  exact: (@federer_4_2_26_support_subset R h2 n Full hFull nu m D hDQ x hx).
have hDD : Cong D D.
  exists K; by rewrite subrr nu_flat_size_zero.
have [V [hV [hB hDV]]] := @nu_closure_supported_representative R h2 n nu m
  K D D hNu hRet hDQ hFinite hSup (ex_intro _ K hD) hDD.
exists V; split; first exact hV.
split.
  have [J hJ] := hDV.
  apply: (@nu_flat_retract_null R h2 n Full hFull nu K J m (D - V) hRet _ hJ).
  exact: integral_flat_current_subtract_supported hDF
    (rectifiable_current_is_integral_flat_supported hV).
rewrite -(@nu_closure_full_representative_mass R h2 n nu m hFull V hNu hB)
  -(federer_4_2_26_mass_congruence hDV).
exact hM.
Qed.

(** Source for [nu_closure_rectifiable_mass_limit]: the mass limit
    step of Federer 4.2.15, p. 413, for (4.2.16)^nu on p. 431.
    Telescope balanced rectifiable differences and take their
    actual ordinary sum using the completeness of 4.1.24, p. 382. *)
Theorem nu_closure_rectifiable_mass_limit (T : C) :
  IF T -> (Mnu T < +oo)%E ->
  (forall e : R, 0 < e -> exists Q : C,
    RectIn K Q /\ (Mnu (T - Q) < e%:E)%E) ->
  exists S : C, RectIn K S /\ Cong T S.
Proof.
move=> hT hMT hAp.
have [Q hQ] := choice (fun i => hAp (q i)
  (@nu_deformation_approximation_error_positive R i)).
pose D i := Q i.+1 - Q i.
have hQF i : IF (Q i).
  exists K; exact: rectifiable_current_is_integral_flat_supported (hQ i).1.
have hDiff i : RectIn K (D i).
  exact: rectifiable_current_subtract (hQ i.+1).1 (hQ i).1.
have hMD i : (Mnu (D i) <= (q i.+1 + q i)%:E)%E.
  have e : D i = -(T - Q i.+1) + (T - Q i) by rewrite opprB addrA subrK.
  have hNeg : IF (-(T - Q i.+1)).
    rewrite opprB; exact: nu_gif_sub (hQF i.+1) hT.
  have hPos : IF (T - Q i) := nu_gif_sub hT (hQF i).
  rewrite e; apply: le_trans
    (@federer_4_2_26_mass_subadditive R h2 n Full hFull nu m _ _ hNeg hPos) _.
  rewrite nu_mass_negate EFinD.
  exact: leeD (ltW (hQ i.+1).2) (ltW (hQ i).2).
pose a i := q i.+1 + q i.
have [V hV] := choice (fun i => @nu_closure_small_difference_lift
  (D i) (a i) (hDiff i) (hMD i)).
have ha i : 0 <= a i.
  rewrite /a.
  exact: addr_ge0 (ltW (@nu_deformation_approximation_error_positive R i.+1))
    (ltW (@nu_deformation_approximation_error_positive R i)).
have hMonotone i : q i.+1 <= q i.
  have hTwo : (0 : R) < 2 by rewrite ltr0n.
  have hPos : (0 : R) <= 2^-1 by rewrite invr_ge0; exact: ltW hTwo.
  have hLe : (2^-1 : R) <= 1.
    by rewrite invr_le1 ?unitfE ?(gt_eqF hTwo) ?ler1n.
  have hPower : 0 <= (2^-1 : R)^+i.+2 := exprn_ge0 _ hPos.
  have hBound := ler_wpM2r hPower hLe.
  rewrite /nu_deformation_approximation_error [X in X <= _]exprS.
  by rewrite mul1r in hBound.
have hSum : (nonnegative_sum setT (fun i => (a i)%:E) < +oo)%E.
  apply: le_lt_trans _ (ltry (1 : R)).
  apply: nonnegative_series_prefix_bound => N.
  have hPrefix j : nonnegative_sum [set i | (i < j)%N]
      (fun i => (a i)%:E) = (\sum_(i < j) a i)%:E.
    elim: j => [|j ih].
      by rewrite nonnegative_sum_nat_prefix_zero big_ord0.
    rewrite nonnegative_sum_nat_prefix_succ; last first.
      by move=> i; rewrite lee_fin ha.
    by rewrite ih big_ord_recr EFinD.
  rewrite hPrefix lee_fin.
  apply: le_trans _ (@nu_deformation_approximation_error_sum R N).
  apply: ler_sum => i _.
  exact: lerD (hMonotone i) (lexx _).
have [W [hW [hWL _]]] := @rectifiable_current_mass_series_exists
  R h2 n m Full hFull K V a (fun i => (hV i).1) ha hSum (fun i => (hV i).2.2).
pose P k := Q 0%N + \sum_(i < k) V i.
pose S := Q 0%N + W.
have hP k : RectIn K (P k).
  exact: rectifiable_current_add (hQ 0%N).1
    (@rectifiable_current_prefix R h2 n m Full hFull K V (fun i => (hV i).1) k).
have hS : RectIn K S := rectifiable_current_add (hQ 0%N).1 hW.
have hPQ k : Fnu K (Q k - P k) = 0%E.
  elim: k => [|k ih].
    by rewrite /P big_ord0 addr0 subrr nu_flat_size_zero.
  have eP : P k.+1 = P k + V k by rewrite /P big_ord_recr addrA.
  have eQ : Q k.+1 = Q k + D k by rewrite /D addrC subrK.
  have e : Q k.+1 - P k.+1 = (Q k - P k) + (D k - V k).
    by rewrite {1}eQ eP opprD addrACA.
  have hB := @nu_flat_size_add_any R h2 n Full hFull nu K m
    (Q k - P k) (D k - V k).
  apply/eqP; rewrite eq_le nu_flat_size_nonnegative andbT e.
  by move: hB; rewrite ih (hV k).2.1 adde0.
have [J hJ] := hT.
pose U0 := smooth_compact_union K J.
have [L hL] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) Full hFull U0.
have hKL : car K `<=` car L.
  move=> x hx; exact: (norm_domain_interior_member hNX (hL x (or_introl hx))).
have hTk k : (Fnu L (T - Q k) < (q k)%:E)%E.
  apply: le_lt_trans _ (hQ k).2.
  apply: (@federer_4_2_26_mass_flat_le R h2 n Full hFull nu L m _
    (nu_gif_sub hT (hQF k))).
  move=> x hx; apply: hL.
  have hT0 := @integral_flat_current_compact_monotone R h2 n Full hFull
    J U0 (fun _ hx => or_intror hx) m T hJ.
  have hQ0 := @integral_flat_current_compact_monotone R h2 n Full hFull
    K U0 (fun _ hx => or_introl hx) m (Q k)
    (rectifiable_current_is_integral_flat_supported (hQ k).1).
  exact: (@nu_flat_support_in R h2 n Full hFull U0 m (T - Q k)
    (integral_flat_current_subtract_supported hT0 hQ0) x hx).
have hTP : @nu_deformation_flat_limit R h2 n Full hFull nu L m T P.
  move=> e he; have [N hN] := nu_deformation_approximation_error_small he.
  exists N=> k hk.
  have eDiff : T - P k = (T - Q k) + (Q k - P k) by rewrite addrA subrK.
  rewrite eDiff; apply: le_lt_trans
    (@nu_flat_size_add_any R h2 n Full hFull nu L m _ _) _.
  have hZero : Fnu L (Q k - P k) = 0%E.
    apply/eqP; rewrite eq_le nu_flat_size_nonnegative andbT -(hPQ k).
    exact: (@nu_flat_size_mono R h2 n Full hFull nu K L m
      (Q k - P k) hKL).
  rewrite hZero adde0; apply: lt_trans (hTk k) _.
  by rewrite lte_fin; exact: hN k hk.
have hSP : @nu_deformation_flat_limit R h2 n Full hFull nu L m S P.
  move=> e he; have [N hN] := hWL e he; exists N=> k hk.
  have eDiff : S - P k = W - \sum_(i < k) V i.
    by rewrite /S /P opprD addrACA subrr add0r.
  have hMass := @nu_flat_size_le_rect_mass R h2 n Full hFull nu K m
    (S - P k) (rectifiable_current_subtract hS (hP k)).
  apply: le_lt_trans (le_trans
    (@nu_flat_size_mono R h2 n Full hFull nu K L m (S - P k) hKL) hMass) _.
  by rewrite eDiff; exact: hN k hk.
exists S; split; first exact hS.
exists L; exact: (@nu_deformation_flat_limit_equal_size R h2 n Full hFull
  L nu m T S P hTP hSP).
Qed.
End NuClosureMassLift.
