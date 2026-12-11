(** Federer (1969), 4.2.16, pp. 413–414, the case m = 0 of the proof of
    (1).  Federer applies 4.2.1, p. 396, with u(x) = dist(x,E) to infer
      int*_0^b sum_i F_K[(T - Q_i) restricted E_r] dL^1 r < oo
    for 0 < b < oo, where E_r = {x : u(x) <= r}, hence
      (T restricted E_r)(1) = lim_i (Q_i restricted E_r)(1) in Z
    for L^1 almost all r.

    In degree zero the estimate of 4.2.1 is used here through the value
    S(gamma) of 4.1.8, p. 361, on a fixed test form gamma with values in
    [0,1] which equals one on an open set W containing K
    (IntegralClosureZeroTotal).  For a Lipschitzian u and a decomposition
    T = A + boundary B with A in N_(0,K)(R^n) and B in N_(1,K)(R^n), the
    formula of 4.2.1, p. 395,
      (boundary B) restricted {u <= r}
        = boundary (B restricted {u <= r}) - <B,u,r+>,
    gives |(T restricted {u <= r})(gamma)| <= M(A) + M(B) + M<B,u,r+>.
    With M(A) + M(B) = F_K(T) (4.1.12, p. 367) and the slice mass estimate
    of 4.2.1, p. 395, one obtains
      int*_a^b |(T restricted {u <= r})(gamma)| dL^1 r
        <= (b - a + Lip(u)) F_K(T).
    Instead of a summable sequence Q_i, members Q_i of I_(0,K)(R^n) with
    F_K(T - Q_i) < 1/(i+1) are used, and the conclusion
    "(T restricted {u <= r})(gamma) is an integer for L^1 almost all r > 0"
    follows from IntegralClosureAlmost and IntegralClosureZeroTotal. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws AlternatingForms AlternatingZero
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentBoundarySupport CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentIntegrationCriterion CurrentMassSealed CurrentMassBasic
  CurrentMassRepresentation CurrentZeroCovectorMaps CurrentPointEvaluation
  CurrentMeasurableRestriction CurrentSlicesUP CurrentSliceNormal
  CurrentSliceMonotoneIntegral CurrentSliceFlatLength CurrentFlatNorm
  NormalCurrentsUP NormalCurrentBoundary NormalCurrentLinear
  NormalCurrentFlatMinimumPair CompactRepresentedCurrentMass
  NormalisedCurrentSealed DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP IntegralCurrentClassesUP
  IntegralCurrentInclusions LipschitzUP LipschitzConstant LipschitzBasic
  MetricLocalLipschitzContinuity LebesgueScalarMeasure
  LebesgueIntervalCharacteristics MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureSubsetIntegral PartialFunctionUP
  PartialFunctionBasic IntegralClosureStatements IntegralClosureAlmost
  IntegralClosureZeroTotal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [integral_closure_inverse_small]: Federer 4.2.16, p. 413,
    "sum_i F_K(T - Q_i) < oo"; in its place the members Q_i are chosen
    with F_K(T - Q_i) < 1/(i+1).  Supporting lemma (archimedean
    property): the numbers 1/(i+1) take arbitrarily small values. *)
Lemma integral_closure_inverse_small (R : realType) (epsilon : R) :
  0 < epsilon -> exists i : nat, (i.+1%:R)^-1 < epsilon.
Proof.
move=> hEpsilon.
have hInverse : 0 <= epsilon^-1 by rewrite invr_ge0 ltW.
exists (Num.Def.archi_bound epsilon^-1).
rewrite invf_plt ?posrE ?ltr0n //.
by rewrite (lt_le_trans (archi_boundP hInverse)) // ler_nat.
Qed.

Section IntegralClosureZeroSlice.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation UT := (current_domain R n Full).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation DT := (@current_test_space R h2 n Full hFull 0%N).
Local Notation value := (@current_test_value R h2 n Full hFull 0%N).
Local Notation action := (@current_value R h2 n Full hFull 0%N).
Local Notation M k := (@CurrentMass.value R h2 n k Full hFull).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Local Notation F k K := (@current_flat_norm R h2 n k Full hFull K).
Local Notation Normal k K :=
  (@normal_currents_supported_in R h2 n Full hFull k K).
Local Notation Integral k K :=
  (@is_integral_current_supported_in R h2 n Full hFull k K).
Local Notation Representable k :=
  (@is_integration_representable_current R h2 n k Full hFull).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (lebesgue_scalar_is_measure R).

Variable K : Index.
Variable gamma : DT.
Variable W : set X.
Hypothesis hW : @open XT W.
Hypothesis hKW : smooth_compact_carrier K `<=` W.
Hypothesis hRange : forall x,
  0 <= @current_zero_form_coefficient R n (value gamma x) <= 1.
Hypothesis hOne : forall x, W x -> value gamma x = @zero_form R X R^o 1.
Variable u : X -> R.
Hypothesis hLip : @is_metric_lipschitz R XT (real_line_metric R) setT u.
Local Notation L := (metric_lipschitz_constant hLip).
(** Source for [huc]: Federer 4.2.1, p. 395, "u is a Lipschitzian real
    valued function"; section-local continuity of u, as required by the
    slices <T,u,r+> of 4.2.1 and the restrictions to {x : u(x) <= r}. *)
Let huc : continuous (u : XT -> real_line_metric R) :=
  metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip).
Local Notation E r := (@current_slice_closed_sublevel R n Full u r).
Local Notation restrict k T hT r :=
  (@current_measurable_restriction R h2 n k Full hFull T hT (E r)
    (@current_slice_closed_sublevel_measurable R h2 n Full hFull u huc k T
      hT r)).
Local Notation slice B hB hBB r :=
  (@current_slice_plus R h2 n 0%N Full hFull u huc B hB hBB r).

(** Source for [integral_closure_zero_sublevel_closed]: Federer 4.2.16,
    p. 413, "E_r = {x: dist(x,E) <= r}".  Supporting lemma: for the
    continuous function u the sublevel set {x : u(x) <= r} is closed. *)
Lemma integral_closure_zero_sublevel_closed (r : R) :
  @closed XT [set x : X | u x <= r].
Proof.
change (closed ((u : XT -> real_line_metric R) @^-1` [set t : R | t <= r])).
exact: ((@continuous_closedP XT (real_line_metric R) _).1 huc _
  (@closed_le R r)).
Qed.

(** Source for [integral_closure_zero_sublevel_value_bound]: Federer
    4.2.1, p. 396, the decomposition
      T restricted {u <= r} = A restricted {u <= r}
        + boundary (B restricted {u <= r}) - <B,u,r+>
    for T = A + boundary B, used in degree zero for 4.2.16, p. 414.
    Supporting lemma: |(T restricted {u <= r})(gamma)| <= M(A) + M(B) +
    M<B,u,r+> for A in N_(0,K)(R^n) and B in N_(1,K)(R^n); the term of
    boundary (B restricted {u <= r}) vanishes because gamma is one near
    K (4.1.8, p. 361). *)
Lemma integral_closure_zero_sublevel_value_bound (T : C 0%N)
    (hT : Representable 0%N T) (A : C 0%N) (B : C 1%N)
    (hA : Normal 0%N K A) (hB : Normal 1%N K B) :
  T = A + bd 0%N B -> forall r : R,
  (`|action (restrict 0%N T hT r) gamma|%:E <=
    M 0%N A + M 1%N B + M 0%N (slice B hB.1.1.1 hB.1.1.2 r))%E.
Proof.
move=> hTAB r.
have hBd := normal_current_boundary hB.1.
have hSum := (@normal_current_linear R h2 n Full hFull 0%N 1 A (bd 0%N B)
  hA.1 hBd).1.1.
have hFirst := @current_sublevel_restriction_normal_linear R h2 n 0%N Full
  hFull u huc A (bd 0%N B) hA.1 hBd 1 r hA.1.1.1 hB.1.1.2 hSum.
have hEq : T = 1 *: A + bd 0%N B by rewrite scale1r.
have hRename := @current_measurable_restriction_congruence R h2 n 0%N Full
  hFull (E r) T (1 *: A + bd 0%N B) hT hSum
  (@current_slice_closed_sublevel_measurable R h2 n Full hFull u huc 0%N T
    hT r)
  (@current_slice_closed_sublevel_measurable R h2 n Full hFull u huc 0%N
    (1 *: A + bd 0%N B) hSum r) hEq.
have hForm := @current_slice_plus_closed_sublevel_form R h2 n 0%N Full hFull
  u huc B hB.1.1.1 hB.1.1.2 r.
have hSub : spt 1%N (restrict 1%N B hB.1.1.1 r) `<=` smooth_compact_carrier K.
  move=> x hx; apply: hB.2.
  exact: current_measurable_restriction_support_subset hx.
have hZero := integral_closure_zero_value_boundary hW hOne
  (current_support_compact_bound hSub) (fun x hx => hKW (hSub x hx)).
have hSliceValue : action (slice B hB.1.1.1 hB.1.1.2 r) gamma =
    - action (@current_measurable_restriction R h2 n 0%N Full hFull
      (bd 0%N B) hB.1.1.2 (E r)
      (@current_slice_closed_sublevel_measurable R h2 n Full hFull u huc 0%N
        (bd 0%N B) hB.1.1.2 r)) gamma.
  by rewrite hForm raddfB hom_addE hZero add0r -[- action _]scaleN1r
    hom_scaleE scaleN1r.
have hValue : action (restrict 0%N T hT r) gamma =
    action (restrict 0%N A hA.1.1.1 r) gamma -
    action (slice B hB.1.1.1 hB.1.1.2 r) gamma.
  by rewrite hRename hFirst raddfD hom_addE current_value_scale mul1r
    hSliceValue opprK.
rewrite hValue.
apply: (le_trans (y := (`|action (restrict 0%N A hA.1.1.1 r) gamma| +
  `|action (slice B hB.1.1.1 hB.1.1.2 r) gamma|)%:E)).
  by rewrite lee_fin ler_normB.
rewrite EFinD; apply: leeD; last exact: integral_closure_zero_value_mass.
apply: (le_trans (integral_closure_zero_value_mass hRange _)).
apply: (le_trans (current_sublevel_restriction_mass_le huc hA.1.1.1 r)).
exact: (leeDl _ (@current_mass_nonnegative R h2 n 1%N Full hFull B)).
Qed.

(** Source for [integral_closure_zero_sublevel_upper_integral]: Federer
    4.2.1, p. 396, the second upper-integral estimate
      int*_a^b F_K[T restricted {u <= r}] dL^1 r <= (b - a + Lip(u))
      F_K(T),
    as applied in 4.2.16, p. 413, with m = 0.  Supporting lemma, the
    degree-zero analogue for the value on gamma (paraphrase): for T in
    N_(0,K)(R^n) and a < b,
      int*_a^b |(T restricted {u <= r})(gamma)| dL^1 r
        <= (b - a + Lip(u)) F_K(T). *)
Theorem integral_closure_zero_sublevel_upper_integral (T : C 0%N)
    (hT : Normal 0%N K T) (a b : R) : a < b ->
  (measure_subset_upper_integral L1 `]a, b[
    (partial_function_total (fun r : R =>
      (`|action (restrict 0%N T hT.1.1.1 r) gamma|%:E)%E)) <=
  (b - a + L)%:E * F 0%N K T)%E.
Proof.
move=> hab.
have [A [B [hA [hB [hDecomposition hCost]]]]] :=
  normal_current_flat_minimum_pair hT.
pose muB := @NormalisedCurrent.measure R h2 n 1%N Full hFull B hB.1.1.1.
pose band := current_slice_monotone_between (fun x : UT => u (set_val x)) a b.
pose G := fun r : R => (`|action (restrict 0%N T hT.1.1.1 r) gamma|%:E)%E.
pose H := fun r : R => M 0%N (slice B hB.1.1.1 hB.1.1.2 r).
have hSMass := @current_slice_plus_open_interval_upper_integral
  R h2 n 0%N Full hFull u hLip B hB.1 a b.
change (is_true (measure_subset_upper_integral L1 `]a, b[
  (partial_function_total H) <= L%:E * muB band)%E) in hSMass.
pose hmB := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n 1%N Full hFull B hB.1.1.1)).
have hTotalB : (muB setT < +oo)%E.
  have hMass := @compact_represented_current_finite_mass
    R h2 n 1%N Full hFull B hB.1.1.1 hB.1.2.
  by rewrite /muB -(@current_represented_mass_total R h2 n 1%N Full hFull B
    hB.1.1.1).
have hMassA : (M 0%N A < +oo)%E := @compact_represented_current_finite_mass
  R h2 n 0%N Full hFull A hA.1.1.1 hA.1.2.
have hMassB : (M 1%N B < +oo)%E := @compact_represented_current_finite_mass
  R h2 n 1%N Full hFull B hB.1.1.1 hB.1.2.
have hCNum : M 0%N A + M 1%N B \is a fin_num.
  by rewrite (ge0_fin_numE (adde_ge0 (current_mass_nonnegative _)
    (current_mass_nonnegative _))) (lte_add_pinfty hMassA hMassB).
have hGFin : ((M 0%N A + M 1%N B) * (b - a)%:E < +oo)%E.
  by rewrite -(fineK hCNum) -EFinM; exact: ltry.
have hBandLe : (muB band <= muB setT)%E := measure_mono hmB (subsetT _).
have hBandNum : muB band \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative hmB _))
    (le_lt_trans hBandLe hTotalB).
have hHFin : (L%:E * muB band < +oo)%E.
  by rewrite -(fineK hBandNum) -EFinM; exact: ltry.
have hCNonnegative : (0 <= M 0%N A + M 1%N B)%E.
  exact: adde_ge0 (current_mass_nonnegative _) (current_mass_nonnegative _).
have hInterval := lebesgue_open_interval_measurable a b.
have hConstant := @current_slice_lebesgue_upper_constant R `]a, b[
  (M 0%N A + M 1%N B) hInterval hCNonnegative.
have hConstantLe : (measure_subset_upper_integral L1 `]a, b[
    (partial_function_total (fun _ : R => (M 0%N A + M 1%N B)%E)) <=
  (M 0%N A + M 1%N B) * L1 `]a, b[)%E by rewrite hConstant.
have hLength := lebesgue_open_interval_length (ltW hab).
have hGFinL : ((M 0%N A + M 1%N B) * L1 `]a, b[ < +oo)%E by rewrite hLength.
have hPoint r : (G r <= (M 0%N A + M 1%N B) + H r)%E :=
  integral_closure_zero_sublevel_value_bound hT.1.1.1 hA hB hDecomposition r.
have hBound := @current_slice_lebesgue_upper_pair_bound R `]a, b[ G
  (fun _ : R => (M 0%N A + M 1%N B)%E) H
  ((M 0%N A + M 1%N B) * L1 `]a, b[) (L%:E * muB band)
  hPoint (fun _ : R => hCNonnegative) (fun _ : R => current_mass_nonnegative _)
  hConstantLe hSMass hGFinL hHFin.
rewrite hLength in hBound.
have hLengthE : (0 <= (b - a)%:E)%E by rewrite lee_fin subr_ge0 ltW.
have hLE : (0 <= L%:E)%E.
  by rewrite lee_fin; exact: metric_lipschitz_constant_nonnegative hLip.
have hMuLe : (muB band <= M 1%N B)%E.
  by rewrite (@current_represented_mass_total R h2 n 1%N Full hFull B
    hB.1.1.1).
have hMul := lee_wpmul2l hLE hMuLe.
apply: (le_trans hBound).
apply: (le_trans (leeD (lexx _) hMul)).
rewrite -hCost EFinD (ge0_muleDl _ hLengthE hLE).
rewrite [((M 0%N A + M 1%N B) * (b - a)%:E)%E]muleC.
apply: (leeD (lexx _)).
apply: (lee_wpmul2l hLE).
exact: (leeDr _ (@current_mass_nonnegative R h2 n 0%N Full hFull A)).
Qed.

(** Source for [integral_closure_zero_sublevel_integer]: Federer 4.2.16,
    p. 414: "In case m = 0, then Q_i in P_0(R^n) and we see that
    (T restricted E_r)(1) = lim_(i -> oo) (Q_i restricted E_r)(1) in Z
    for L^1 almost all r".  Direct formalisation for the sublevel sets
    E_r = {x : u(x) <= r} of a Lipschitzian u, with S(1) = S(gamma)
    (4.1.8, p. 361): if T in N_(0,K)(R^n) is in the F_K closure of
    I_(0,K)(R^n), then (T restricted E_r)(gamma) is an integer for L^1
    almost all r > 0.  The summable sequence of the book is replaced by
    members Q_i with F_K(T - Q_i) < 1/(i+1) (IntegralClosureAlmost). *)
Theorem integral_closure_zero_sublevel_integer (T : C 0%N)
    (hT : Normal 0%N K T) :
  (forall epsilon : R, 0 < epsilon -> exists Q : C 0%N,
    Integral 0%N K Q /\ (F 0%N K (T - Q) < epsilon%:E)%E) ->
  measure_almost_everywhere L1 [set r | 0 < r ->
    exists z : int, action (restrict 0%N T hT.1.1.1 r) gamma = z%:~R].
Proof.
move=> hApprox.
have hChoice (i : nat) : exists Q : C 0%N,
    Integral 0%N K Q /\ (F 0%N K (T - Q) < ((i.+1%:R)^-1)%:E)%E.
  by apply: hApprox; rewrite invr_gt0 ltr0n.
have [Q hQ] := choice hChoice.
have hQN (i : nat) : Normal 0%N K (Q i) :=
  integral_current_normal_supported (hQ i).1.
have hDN (i : nat) : Normal 0%N K (T - Q i).
  split; last exact: integral_closure_difference_support hT.2 (hQN i).2.
  have h := @normal_current_linear R h2 n Full hFull 0%N (-1) (Q i) T
    (hQN i).1 hT.1.
  by rewrite scaleN1r addrC in h.
pose G (i : nat) (r : R) :=
  (`|action (restrict 0%N (T - Q i) (hDN i).1.1.1 r) gamma|%:E)%E.
have hG (i : nat) (r : R) : (0 <= G i r)%E by rewrite lee_fin normr_ge0.
have hL0 : 0 <= L := metric_lipschitz_constant_nonnegative hLip.
have hBound (b : R) : 0 < b -> forall i : nat,
    (measure_subset_upper_integral L1 `]0%R, b[
      (partial_function_total (G i)) <= ((b + L) * (i.+1%:R)^-1)%:E)%E.
  move=> hb i.
  have h := integral_closure_zero_sublevel_upper_integral (hDN i) hb.
  rewrite subr0 in h.
  apply: (le_trans h).
  have hbL : (0 <= (b + L)%:E)%E by rewrite lee_fin addr_ge0 // ltW.
  have hScaled := lee_wpmul2l hbL (ltW (hQ i).2).
  by rewrite EFinM.
have hAE := integral_closure_almost_infimum hL0 hG hBound
  (@integral_closure_inverse_small R).
apply: (measure_almost_everywhere_mono hL1 _ hAE) => r hr hr0.
apply: integral_closure_integer_closed => epsilon hEpsilon.
have [i hi] := hr hr0 epsilon hEpsilon.
have hQR := (hQN i).1.1.1.
have [z hz] := integral_closure_zero_integral_closed hKW hOne (hQ i).1
  (@integral_closure_zero_sublevel_closed r)
  (@current_slice_closed_sublevel_measurable R h2 n Full hFull u huc 0%N
    (Q i) hQR r).
have hz' : action (restrict 0%N (Q i) hQR r) gamma = z%:~R := hz.
exists z.
have hSumR := (@normal_current_linear R h2 n Full hFull 0%N 1 (Q i)
  (T - Q i) (hQN i).1 (hDN i).1).1.1.
have hLin := @current_sublevel_restriction_normal_linear R h2 n 0%N Full
  hFull u huc (Q i) (T - Q i) (hQN i).1 (hDN i).1 1 r hQR (hDN i).1.1.1 hSumR.
have hEq : T = 1 *: Q i + (T - Q i) by rewrite scale1r addrCA subrr addr0.
have hRename := @current_measurable_restriction_congruence R h2 n 0%N Full
  hFull (E r) T (1 *: Q i + (T - Q i)) hT.1.1.1 hSumR
  (@current_slice_closed_sublevel_measurable R h2 n Full hFull u huc 0%N T
    hT.1.1.1 r)
  (@current_slice_closed_sublevel_measurable R h2 n Full hFull u huc 0%N
    (1 *: Q i + (T - Q i)) hSumR r) hEq.
rewrite hRename hLin raddfD hom_addE current_value_scale mul1r hz'.
rewrite [z%:~R + _]addrC addrK.
by rewrite -lte_fin.
Qed.
End IntegralClosureZeroSlice.
