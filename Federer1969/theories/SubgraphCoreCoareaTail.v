(** Federer (1969), 4.5.9 (3), pp. 482 and 494. The perimeter
    integral in (13) is finite on compact base sets. Thus both tails
    of the heights contain actual locally rectifiable level boundaries
    of arbitrarily small perimeter there. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentMassSealed CurrentMassBasic NormalCurrentsUP NormalCurrentFiniteMass
  IntegralCurrentClassesUP IntegralCurrentLocalClasses
  NormalTopSlabForm NormalTopCoefficient
  OpenEuclideanCharacteristicCurrent SubgraphHeightLevelRectifiable
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanOneCoordinate
  ScalarEuclideanApproximateLimits LebesgueScalarMeasure MeasureUP
  MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureUpperIntegralMonotone
  CharacteristicFunctionUP CharacteristicFunctionSealed
  SummableRealFunctionUP MeasureFiniteCharacteristicIntegral
  ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci
  RadonMeasureUP TopologicalBorel SubgraphSmoothingBoundaryVariation
  SubgraphCurrentStatement SubgraphHeightLevelPushforward
  SubgraphHeightSliceGeometry SubgraphHeightSliceEndpoint
  SubgraphLevelVariationBorel
  SubgraphHeightCoarea.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreCoareaTail.
Variable R : realType.
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (@lebesgue_scalar_is_measure R).

(** Source for [subgraph_core_coarea_small_on_interval]: the use
    of the finite perimeter integral in Federer 4.5.9 (3), p. 494.
    The constant lower function on a sufficiently long interval
    would exceed the integral if there were no small good height. *)
Local Lemma subgraph_core_coarea_small_on_interval (u : R -> \bar R)
    (M : \bar R) (G : set R) (a b eps : R) :
  a <= b -> 0 < eps -> (M < (eps * (b - a))%:E)%E ->
  (forall s, (0 <= u s)%E) ->
  is_measure_integral Leb (partial_function_total u) M ->
  measure_almost_everywhere Leb G ->
  exists s, s \in (`]a, b[) /\ G s /\ (u s < eps%:E)%E.
Proof.
move=> hab heps hBudget hNonneg hI hG.
case: (pselect (exists s, s \in (`]a, b[) /\ G s /\ (u s < eps%:E)%E))
  => [//|hNone].
pose A := [set s : R | s \in (`]a, b[)].
pose chi := @CharacteristicFunction.value R R A.
have hChi := @CharacteristicFunction.laws R R A.
pose w := real_total_integrand (fun s => eps * chi s).
pose P := partial_function_total u.
have hW := @measure_positive_characteristic_integral R R Leb hLeb
  A chi eps hChi (lebesgue_scalar_open_interval_measurable a b) heps.
have hLe : measure_almost_everywhere Leb (partial_extended_le_locus w P).
  apply: (measure_almost_everywhere_mono hLeb _ hG) => s hs.
  case: (pselect (A s))=> hIn.
  - exists eps%:E, (u s); split.
      by rewrite /w /chi real_total_integrand_graph
        (characteristic_on_set hChi hIn) mulr1.
    split; first by [].
    rewrite leNgt; apply/negP=> hSmall; apply: hNone.
    by exists s.
  exists 0%E, (u s); split.
    by rewrite /w /chi real_total_integrand_graph
      (characteristic_off_set hChi hIn) mulr0.
  exact: (conj erefl (hNonneg s)).
have hLower := @measure_upper_integral_monotone R R Leb hLeb w P hLe.
have eW := measure_upper_integral_unique
  (measure_upper_integral_specification Leb w) hW.2.1.
have eU := measure_upper_integral_unique
  (measure_upper_integral_specification Leb P) hI.2.1.
rewrite eW eU /A (lebesgue_scalar_open_interval hab) -EFinM in hLower.
by move: hBudget; rewrite ltNge hLower.
Qed.

Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Y := (R_n R 1).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C m := (@current_space R h2 n setT hV m).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation rep := (@is_integration_representable_current R h2 n d setT hV).
Local Notation rectB := (@is_locally_rectifiable_current R h2 n setT hV d).
Local Notation var Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV Q hQ).
Local Notation currentmass m := (@CurrentMass.value R h2 n m setT hV).
Local Notation hyp f T := (@subgraph_current_hypotheses R h2 n T f).

Variables (f : Z -> R) (T : C n).
Hypothesis hHyp : hyp f T.
Local Notation hf := (let: And3 hF _ _ := hHyp in hF).
Local Notation level s := (@subgraph_height_level_current R h2 n f hf s).

(** Source for [subgraph_core_coarea_good_levels]: the good levels
    for the choice in Federer 4.5.9 (3), p. 494. It uses the actual
    level boundaries of (12), proved on p. 489. *)
Lemma subgraph_core_coarea_good_levels :
  measure_almost_everywhere Leb
    [set s : R | rep (bd (level s)) /\ rectB (bd (level s))].
Proof.
pose P : set Y := [set y | rep (bd (level (y ord0)))].
have hP : measure_almost_everywhere (@euclidean_lebesgue_measure R 1) P.
  exact: (@subgraph_height_level_boundary_representable R h2 d f T hHyp).
have e s : euclidean_one_embed s ord0 = s := @euclidean_one_embedK R s.
have ePre : (@euclidean_one_embed R) @^-1` (~` P) =
    ~` [set s : R | rep (bd (level s))].
  apply: funext=> s; apply: propext.
  by rewrite /P /= e.
have hRep : measure_almost_everywhere Leb [set s | rep (bd (level s))].
  move: hP; rewrite /measure_almost_everywhere
    (@euclidean_one_embed_measure_preimage R (~` P)) ePre.
  by [].
apply: (measure_almost_everywhere_mono hLeb _ hRep) => s hs.
split; first exact: hs.
pose B := @subgraph_height_superlevel R n f s.
pose hB := @subgraph_height_superlevel_measurable R n f s hf.
change (rep (bd (level s))) in hs.
have eL : level s =
    @open_euclidean_characteristic_current R h2 n setT hV B hB by [].
rewrite eL in hs *.
exact: (@characteristic_boundary_locally_rectifiable R h2 d hV B hB hs).
Qed.

(** Source for [subgraph_core_coarea_tail_finite_borel]: the high and low
    levels chosen from the finite perimeter integral in Federer
    4.5.9 (3), p. 494. Any further almost-everywhere condition on
    the height can be imposed in both choices. *)
Theorem subgraph_core_coarea_tail_finite_borel (hB : rep (bd T)) (K : set EZ)
    (G : set R) (tau eps : R) : borel_set K ->
  (var (bd T) hB K < +oo)%E -> 0 < eps ->
  measure_almost_everywhere Leb G ->
  (exists s (hS : rep (bd (level s))), tau < s /\ G s /\
    rectB (bd (level s)) /\ (var (bd (level s)) hS K < eps%:E)%E) /\
  (exists s (hS : rep (bd (level s))), s < tau /\ G s /\
    rectB (bd (level s)) /\ (var (bd (level s)) hS K < eps%:E)%E).
Proof.
move=> hKB hFinite heps hG.
pose u s := @subgraph_level_variation R h2 d (bd (level s)) K.
pose mu := var (bd T) hB.
have hMu := @current_open_ambient_variation_measure R h2 n d setT hV
  (bd T) hB.
have hI := @federer_4_5_9_13_variation R h2 d f T hHyp hB K hKB.
have hNonneg s : (0 <= u s)%E.
  rewrite /u /subgraph_level_variation; case: pselect=> [hs|_].
  2: exact: lexx.
  exact: (measure_nonnegative (@current_open_ambient_variation_measure
    R h2 n d setT hV (bd (level s)) hs) K).
have hFin : mu K \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hMu K)).
  exact: hFinite.
pose M := fine (mu K).
have eM : M%:E = mu K by exact: fineK hFin.
have hM0 : 0 <= M.
  by rewrite -lee_fin eM; exact: measure_nonnegative hMu K.
pose ell := 1 + M / eps.
have hEll : 0 < ell.
  apply: lt_le_trans ltr01 _.
  by rewrite /ell lerDl; exact: divr_ge0 hM0 (ltW heps).
have hWide : (mu K < (eps * ell)%:E)%E.
  rewrite -eM lte_fin /ell mulrDr mulr1 [eps * (M / eps)]mulrC.
  by rewrite (mulfVK (lt0r_neq0 heps)) addrC ltrDl.
have hGood := measure_almost_everywhere_and hLeb hG
  subgraph_core_coarea_good_levels.
have hBand (a b : R) : a <= b -> b - a = ell ->
    exists s (hS : rep (bd (level s))), s \in (`]a,b[) /\ G s /\
      rectB (bd (level s)) /\ (var (bd (level s)) hS K < eps%:E)%E.
  move=> hab eab.
  have hBudget : (mu K < (eps * (b - a))%:E)%E by rewrite eab.
  have [s [hIn [[hs [hS hR]] hSmall]]] :=
    @subgraph_core_coarea_small_on_interval u (mu K) _ a b eps
      hab heps hBudget hNonneg hI hGood.
  exists s, hS; repeat split=> //.
  move: hSmall.
  by rewrite /u (subgraph_level_variation_represented hS).
split.
- have hLe : tau <= tau + ell by rewrite lerDl (ltW hEll).
  have e : tau + ell - tau = ell by rewrite [tau + ell]addrC addrK.
  have [s [hS [hIn hS'']]] := hBand tau (tau + ell) hLe e.
  move: hIn; rewrite in_itv /= => /andP[hIn _].
  by exists s, hS.
- have hLe : tau - ell <= tau.
    by rewrite lerBlDr lerDl (ltW hEll).
  have e : tau - (tau - ell) = ell by rewrite opprB [tau + _]addrC subrK.
  have [s [hS [hIn hS'']]] := hBand (tau - ell) tau hLe e.
  move: hIn; rewrite in_itv /= => /andP[_ hIn].
  by exists s, hS.
Qed.

(** Source for [subgraph_core_coarea_tail]: the choice of levels in
    Federer 4.5.9 (3), p. 494, localized to any compact base set. *)
Theorem subgraph_core_coarea_tail (hB : rep (bd T)) (K : set EZ)
    (G : set R) (tau eps : R) : compact K -> 0 < eps ->
  measure_almost_everywhere Leb G ->
  (exists s (hS : rep (bd (level s))), tau < s /\ G s /\
    rectB (bd (level s)) /\ (var (bd (level s)) hS K < eps%:E)%E) /\
  (exists s (hS : rep (bd (level s))), s < tau /\ G s /\
    rectB (bd (level s)) /\ (var (bd (level s)) hS K < eps%:E)%E).
Proof.
move=> hK.
have hRad := @subgraph_base_variation_radon R h2 n d (bd T) hB.
exact: (@subgraph_core_coarea_tail_finite_borel hB K G tau eps
  (closed_borel_set (compact_closed (radon_hausdorff hRad) hK))
  (radon_compact_finite hRad hK)).
Qed.

(** Source for [subgraph_core_coarea_tail_normal_boundary_finite]:
    the finiteness of M(boundary T) in the compact-support case of
    Federer 4.5.9 (3), p. 494. *)
Lemma subgraph_core_coarea_tail_normal_boundary_finite
    (hN : @is_normal_current R h2 n setT hV n T)
    (hB : rep (bd T)) : (var (bd T) hB setT < +oo)%E.
Proof.
have hFinite : (currentmass n T + currentmass d (bd T) < +oo)%E :=
  @normal_current_finite_normal_mass R h2 n setT hV n T hN.
rewrite current_open_ambient_variation_total.
apply: le_lt_trans _ hFinite.
exact: (leeDr (currentmass d (bd T))
  (@current_mass_nonnegative R h2 n n setT hV T)).
Qed.

(** Source for [subgraph_core_coarea_tail_normal]: the whole-space
    perimeter choice in Federer 4.5.9 (3), p. 494, for the case
    of compact support. The perimeter is ordinary boundary mass. *)
Theorem subgraph_core_coarea_tail_normal
    (hN : @is_normal_current R h2 n setT hV n T)
    (G : set R) (tau eps : R) : 0 < eps -> measure_almost_everywhere Leb G ->
  (exists s, tau < s /\ G s /\ rectB (bd (level s)) /\
    (currentmass d (bd (level s)) < eps%:E)%E) /\
  (exists s, s < tau /\ G s /\ rectB (bd (level s)) /\
    (currentmass d (bd (level s)) < eps%:E)%E).
Proof.
move=> heps hG.
have hB : rep (bd T) := hN.1.2.
have hMass := @subgraph_core_coarea_tail_normal_boundary_finite hN hB.
have [hUpper hLower] := @subgraph_core_coarea_tail_finite_borel
  hB setT G tau eps (open_borel_set (@openT EZ)) hMass heps hG.
split.
- have [s [hS [hs [hGs [hR hVar]]]]] := hUpper.
  rewrite current_open_ambient_variation_total in hVar.
  by exists s.
- have [s [hS [hs [hGs [hR hVar]]]]] := hLower.
  rewrite current_open_ambient_variation_total in hVar.
  by exists s.
Qed.

End SubgraphCoreCoareaTail.
