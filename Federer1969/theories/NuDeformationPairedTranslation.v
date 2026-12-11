(** Federer (1969), 4.2.26, pp. 429 and 431. Choose one translation
    and a common subsequence of the paired ordinary approximants.
    The two principal weighted variations converge to the modular
    ones, while both weighted boundary adjustment errors vanish. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness SmoothCompactSet CurrentSpaces CurrentBoundary
  CurrentMassSealed IntegralCurrentClassesUP MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP EuclideanLebesgueDimensions
  CubicalRetractionSymmetry ExtendedRealOrderLimit NonnegativeSum
  NonnegativeSeriesTails FlatChainsModNuCongruence FlatChainsModNuSize
  FlatChainsModNuMass FlatChainsModNuBoundaryApprox
  NuDeformationApproximationSupportSequence NuDeformationTranslation
  NuDeformationTranslationIntegral NuDeformationTranslationVariation
  NuDeformationWeightedConvergenceCommon
  NuDeformationPairedTranslationAdjustment
  NuDeformationPairedTranslationAdmissible NuDeformationPairedTranslationLimit
  NuDeformationPairedTranslationOrdinary.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationPairedTranslation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation E := (inner_metric_space ip).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation IF d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation M d := (@CurrentMass.value R h2 n d Full hFull).
Local Notation Mnu d := (@nu_mass R h2 n Full hFull nu d).
Local Notation Bd d := (@current_boundary R h2 n d Full hFull).
Local Notation spt d := (@current_support R h2 n Full hFull d).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation Cube := (@cubical_unit_cube R n).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation ModVar d := (@nu_deformation_variation R h2 n nu d).
Local Notation q := (@nu_deformation_approximation_error R).
Variable K : smooth_compact_set hNX Full.
Local Notation IFK d :=
  (@is_integral_current_supported_in R h2 n Full hFull d K).
Local Notation Fnu d := (@nu_flat_size R h2 n Full hFull K nu d).
Local Notation Approx d :=
  (@nu_approximating_sequence R h2 n Full hFull nu K d).
Local Notation Var d T hT :=
  (@nu_deformation_integral_variation R h2 n K d T hT).
Local Notation VarLaws d T hT :=
  (@nu_deformation_integral_variation_laws R h2 n K d T hT).
Variable j : nat.
Variable T : C j.+1.
Variables (Rs : nat -> C j.+1) (Qs : nat -> C j).
Hypothesis hRApprox : Approx j.+1 T Rs.
Hypothesis hQApprox : Approx j (Bd j T) Qs.
Local Notation rho := (fun i => Var j.+1 (Rs i) (hRApprox.1 i)).
Local Notation sigma := (fun i => Var j (Qs i) (hQApprox.1 i)).
Local Notation mu := (ModVar j.+1 T).
Local Notation gamma := (ModVar j (Bd j T)).
Local Notation Ordinary a As Bs Cs :=
  (@nu_deformation_paired_ordinary_admissibility R h2 n j nu
    Rs Bs Qs As Cs a).
Local Notation Aw a As hAs :=
  (fun i => W (Var j (As i) (hAs i)) j a).
Local Notation Bw a Bs hBs :=
  (fun i => W (Var j.+1 (Bs i) (hBs i)) j.+1 a).

(** Source for [summable_weight_subsequence_zero]: Federer 4.2.26, p. 431,
    summability gives vanishing correction costs. *)
Local Lemma summable_weight_subsequence_zero (f : nat -> \bar R) phi :
  (forall i, (i <= phi i)%N) -> (forall i, (0 <= f i)%E) ->
  (nonnegative_sum setT f < +oo)%E ->
  extended_order_limit (fun i => f (phi i)) 0.
Proof.
move=> hIndex h0 hSum.
have [_ hHigh] := nonnegative_series_tail_limit h0 hSum.
split=> b hb.
  exists 0%N=> i _; exact: lt_le_trans hb (h0 (phi i)).
have [N hN] := hHigh b hb.
exists N=> i hi.
apply: le_lt_trans _ (hN (phi i) (leq_trans hi (hIndex i))).
exact: (@nonnegative_sum_term R nat [set k | (phi i <= k)%N] f
  (phi i) (leqnn _)).
Qed.

(** Source for [nu_deformation_paired_good_translation]:
    the two approximating sequences of Federer 4.2.26, p. 429,
    used in the deformation on p. 431. The measure comparisons
    use the unscaled original weights and the factor two of
    4.2.7(2). The correction filling is used in degree j+1. *)
Theorem nu_deformation_paired_good_translation (N : set E) :
  (j < n)%N -> IF j.+1 T ->
  (forall x, spt j.+1 T x ->
    norm_domain_interior NX (smooth_compact_carrier K) x) ->
  (Mnu j.+1 T < +oo)%E -> (Mnu j (Bd j T) < +oo)%E ->
  (forall i, (Fnu j (Qs i - Bd j (Rs i)) <= (q i + q i)%:E)%E) ->
  Leb N = 0%E ->
  exists (As : nat -> C j) (Bs : nat -> C j.+1) (Cs : nat -> C j)
    (hAs : forall i, IFK j (As i)) (hBs : forall i, IFK j.+1 (Bs i)),
    (forall i, IFK j (Cs i)) /\
    (forall i, IFK j.+1 (Rs i - Bs i)) /\
    (forall i, Bd j (Rs i - Bs i) = Qs i + As i + Cs i *+ nu /\
      (M j (As i) + M j.+1 (Bs i) <= (q i + q i + q i)%:E)%E) /\
    exists a (phi : nat -> nat),
      ~ N a /\ Cube a /\ Ordinary a As Bs Cs /\
      (forall i, (phi i < phi i.+1)%N) /\
      (W mu j.+1 a <= (2 * 'C(n, j.+1))%:R%:E * Mnu j.+1 T)%E /\
      (W gamma j a <= (2 * 'C(n, j))%:R%:E * Mnu j (Bd j T))%E /\
      (W mu j.+1 a < +oo)%E /\ (W gamma j a < +oo)%E /\
      (forall i, (W (rho (phi i)) j.+1 a < +oo)%E /\
        (W (sigma (phi i)) j a < +oo)%E) /\
      extended_order_limit
        (fun i => W (rho (phi i)) j.+1 a) (W mu j.+1 a) /\
      extended_order_limit
        (fun i => W (sigma (phi i)) j a) (W gamma j a) /\
      (nonnegative_sum setT (Aw a As hAs) < +oo)%E /\
      (nonnegative_sum setT (Bw a Bs hBs) < +oo)%E /\
      extended_order_limit (fun i => Aw a As hAs (phi i)) 0 /\
      extended_order_limit (fun i => Bw a Bs hBs (phi i)) 0.
Proof.
move=> hj hT hTK hMF hNF hCross hNull.
have hd : (j <= n)%N := leq_trans (leqnSn _) hj.
have [As [Bs [Cs hAdjust]]] :=
  @nu_deformation_choose_paired_boundary_adjustments R h2 n Full hFull K
    nu j Rs Qs hRApprox.1 hQApprox.1 hCross.
have hAs i : IFK j (As i) by have [h _ _ _ _] := hAdjust i.
have hBs i : IFK j.+1 (Bs i) by have [_ h _ _ _] := hAdjust i.
have hCs i : IFK j (Cs i) by have [_ _ h _ _] := hAdjust i.
have hRB i : IFK j.+1 (Rs i - Bs i) by have [_ _ _ h _] := hAdjust i.
have hBd i : Bd j (Rs i - Bs i) = Qs i + As i + Cs i *+ nu /\
    (M j (As i) + M j.+1 (Bs i) <= (q i + q i + q i)%:E)%E.
  by have [_ _ _ _ h] := hAdjust i.
have [hMassA hMassB] := @nu_deformation_boundary_adjustment_masses_summable
  R h2 n Full hFull j As Bs (fun i => (hBd i).2).
have hPair := @nu_deformation_weighted_pair_current_almost
  R h2 n nu K j T Rs Qs hT hTK hRApprox hQApprox hj hMF hNF.
have hOrd := @nu_deformation_paired_ordinary_admissibility_almost
  R h2 n K j nu Rs Bs Qs As Cs hj
  hRApprox.1 hBs hRB hQApprox.1 hAs hCs.
have hTBoundary := nu_global_boundary_integral_flat hT.
have [hMu [hRadMu eMu]] := nu_deformation_variation_laws hT hMF.
have [hGamma [hRadGamma eGamma]] :=
  nu_deformation_variation_laws hTBoundary hNF.
pose main (i : 'I_2) := if val i == 0%N then mu else gamma.
pose degrees (i : 'I_2) := if val i == 0%N then j.+1 else j.
pose errDeg k := if k == 0%N then j else j.+1.
pose errors k i := if k == 0%N then Var j (As i) (hAs i)
  else Var j.+1 (Bs i) (hBs i).
have hDegrees i : (degrees i <= n)%N by rewrite /degrees; case: ifP.
have hMain i : is_measure (main i) /\ is_radon_measure (main i) /\
    (main i setT < +oo)%E.
  rewrite /main; case: ifP=> _; [by rewrite eMu|by rewrite eGamma].
have hErrors : @nu_deformation_error_series R n errDeg errors.
  move=> k; rewrite /errDeg /errors; case: ifP=> _; split=> //;
    split=> [i|].
  - by have [hm hr _ _] := VarLaws j (As i) (hAs i).
  - have e : (fun i => Var j (As i) (hAs i) setT) =
        (fun i => M j (As i)).
      apply: funext=> i; by have [_ _ h _] := VarLaws j (As i) (hAs i).
    by rewrite e.
  - by have [hm hr _ _] := VarLaws j.+1 (Bs i) (hBs i).
  - have e : (fun i => Var j.+1 (Bs i) (hBs i) setT) =
        (fun i => M j.+1 (Bs i)).
      apply: funext=> i; by have [_ _ h _] := VarLaws j.+1 (Bs i) (hBs i).
    by rewrite e.
have hBoth := nu_deformation_cubical_event_and hPair hOrd.
have [a [hAvoid [hCube [[hPairA hOrdA] [hBound hSeries]]]]] :=
  @nu_deformation_good_translation_on_event R n 2 main degrees
    errDeg errors N _ hDegrees hMain hErrors hNull hBoth.
have [hWFin [hVFin [phi [hInc [hFin [hLim hBLim]]]]]] := hPairA.
have hIndex i : (i <= phi i)%N.
  elim: i => [|i ih]; first exact: leq0n.
  exact: (leq_ltn_trans ih (hInc i)).
have hMA := (hBound (@ord0 1)).1.
have hMB := (hBound (@Ordinal 2 1 isT)).1.
rewrite /main /degrees /= eMu in hMA.
rewrite /main /degrees /= eGamma in hMB.
have hSumA := hSeries 0%N.
have hSumB := hSeries 1%N.
rewrite /errDeg /errors /= in hSumA hSumB.
have hPosA i : (0 <= Aw a As hAs i)%E.
  have [hm hr _ _] := VarLaws j (As i) (hAs i).
  exact: (nu_deformation_weighted_integral_laws j a hm hr).2.
have hPosB i : (0 <= Bw a Bs hBs i)%E.
  have [hm hr _ _] := VarLaws j.+1 (Bs i) (hBs i).
  exact: (nu_deformation_weighted_integral_laws j.+1 a hm hr).2.
have hSmallA := @summable_weight_subsequence_zero (Aw a As hAs) phi
  hIndex hPosA hSumA.
have hSmallB := @summable_weight_subsequence_zero (Bw a Bs hBs) phi
  hIndex hPosB hSumB.
exists As, Bs, Cs, hAs, hBs; split=> //; split=> //; split=> //.
exists a, phi; split; first exact hAvoid.
split; first exact hCube.
split; first exact hOrdA.
split; first exact hInc.
split; first exact hMA.
split; first exact hMB.
split; first exact hWFin.
split; first exact hVFin.
split; first exact hFin.
split; first exact hLim.
split; first exact hBLim.
split; first exact hSumA.
split; first exact hSumB.
by split.
Qed.
End NuDeformationPairedTranslation.
