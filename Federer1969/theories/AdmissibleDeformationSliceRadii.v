(** Federer (1969), 4.2.2, p. 398: radii r with small
    r^(1-m) M<T,u,r+>.  Federer's estimate
      delta^-1 int_delta^(2 delta) r^(1-m) M<T,u,r+> dL^1 r
        <= delta^-m Lip(u) ||T|| {delta < u < 2 delta}
        <= 2^m Lip(u) int_{u < 2 delta} u^-m d||T||  -> 0
    as delta -> 0+ gives lim inf_{r -> 0+} r^(1-m) M<T,u,r+> = 0.
    We prove the form used afterwards: for every eta > 0, every d > 0 and
    every property P of L^1 almost all r there is r in (0, d) with P r,
    M<T,u,r+> < oo and r^(1-m) M<T,u,r+> <= eta.  The proof argues by
    contradiction on the interval (delta, 2 delta) with the upper-integral
    estimate of 4.2.1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ring lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws LipschitzUP LipschitzBasic
  LipschitzConstant MetricLocalLipschitzContinuity
  CurrentDomain CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed CurrentMassBasic
  CurrentMassRepresentation NormalCurrentsUP IntegralCurrentInclusions
  CurrentSlicesUP CurrentSliceMonotoneIntegral CurrentSliceNormal
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureDensity
  MeasureDensityUP MeasureSubsetIntegral NonnegativeDensitySetLowerBound
  StieltjesContinuityPoints LebesgueScalarMeasure EuclideanLebesgueBoxes
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionality
  PartialExtendedOrderLoci ExtendedRealOrderTopology SummableRealFunctionUP
  AdmissibleDeformationUP AdmissibleDeformationPushforward.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleSliceRadii.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation M := (fun p => @CurrentMass.value R h2 n p Full hFull).
Local Notation L1 := (@lebesgue_scalar_measure R).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation hc := (@admissible_weight_continuous R n u hu).
Variable T : C j.+1.
Hypothesis hAd : is_admissible_degree_current u T.
Local Notation slice r :=
  (@current_slice_plus R h2 n j Full hFull u hc T hAd.1.1.1 hAd.1.1.2 r).
Local Notation mu :=
  (@NormalisedCurrent.measure R h2 n j.+1 Full hFull T hAd.1.1.1).
Local Notation U r := (@current_slice_strict_superlevel R n Full u r).
Local Notation weight := (real_total_integrand
  (fun z : UT => admissible_weight_power u j.+1 (set_val z))).
Local Notation psi := (measure_with_density mu weight).
Local Notation band a b :=
  (current_slice_monotone_between (fun z : UT => u (set_val z)) a b).

Let hm : is_measure mu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n j.+1 Full hFull T hAd.1.1.1)).

(** Source for [admissible_band_density_bound]: on {a < u < 2a} the
    density u^-m is at least (2a)^-m, hence
    (2a)^-m ||T|| {a < u < 2a} <= int_{0 < u <= 2a} u^-m d||T||, the
    second inequality of Federer 4.2.2, p. 398, m = j + 1. *)
Lemma admissible_band_density_bound (a : R) : 0 < a ->
  ((((2 * a) ^+ j.+1)^-1)%:E * mu (band a (2 * a)) <=
    psi (U 0 `&` ~` U (2 * a)))%E.
Proof.
move=> ha.
have hpm := @admissible_density_measure R h2 n u hu j.+1 T hAd.
pose h := fun z : UT => (admissible_weight_power u j.+1 (set_val z))%:E.
have hW : weight = partial_function_total h.
  apply: partial_function_graph_extensionality=> z y.
  by rewrite real_total_integrand_graph; split=> hy; exact: hy.
have hD : is_measure_density mu (partial_function_total h) psi.
  by rewrite -hW; exact: measure_with_density_laws.
have h2a : 0 < 2 * a by rewrite mulr_gt0 // ltr0n.
apply: (@le_trans _ _ (psi (band a (2 * a)))); last first.
  apply: (measure_mono hpm)=> z /andP [h1 h2'].
  split; first exact: lt_trans ha h1.
  by move=> /= hlt; have := lt_trans h2' hlt; rewrite ltxx.
apply: (nonnegative_density_set_lower_bound hm hD).
- move=> z; rewrite lee_fin /admissible_weight_power.
  by rewrite exprn_ge0 // invr_ge0 hu.1.
- by rewrite invr_gt0 exprn_gt0.
- move=> z /andP [h1 h2'].
  have hz : 0 < u (set_val z) := lt_trans ha h1.
  rewrite lee_fin /admissible_weight_power exprVn.
  rewrite lef_pV2 ?posrE ?exprn_gt0 //.
  by apply: lerXn2r; rewrite ?nnegrE ?ltW.
Qed.

(** Source for [admissible_slice_good_radius]: for eta > 0, d > 0 and
    a property P of L^1 almost all r, there is r in (0, d) with P r,
    M<T,u,r+> < oo and r^(1-m) M<T,u,r+> <= eta, m = j + 1; this is
    lim inf_{r -> 0+} r^(1-m) M<T,u,r+> = 0 of Federer 4.2.2, p. 398,
    in the form used for the stated equations. *)
Theorem admissible_slice_good_radius (P : set R) (eta d : R) :
  measure_almost_everywhere L1 P -> 0 < eta -> 0 < d ->
  exists r : R, [/\ 0 < r, r < d, P r, (M j (slice r) < +oo)%E &
    (((r^-1) ^+ j)%:E * M j (slice r) <= eta%:E)%E].
Proof.
move=> hP heta hd.
have hL1 := lebesgue_scalar_is_measure R.
pose L := metric_lipschitz_constant hu.2.
have hL0 : 0 <= L := metric_lipschitz_constant_nonnegative hu.2.
pose q : R := 2 ^+ j.+1.
have hq : 0 < q by rewrite exprn_gt0 // ltr0n.
have hL1pos : 0 < L + 1 := ltr_wpDl hL0 ltr01.
pose e := eta / (2 * (L + 1) * q).
have he : 0 < e by rewrite divr_gt0 // !mulr_gt0 // ltr0n.
have [d0 [hd0 hSmall]] := @admissible_density_small R h2 n u hu j.+1 T hAd e he.
have hmin : 0 < Num.min d d0 by rewrite lt_min hd hd0.
pose a := Num.min d d0 / 4.
have ha : 0 < a by rewrite divr_gt0 // ltr0n.
have h2a : 2 * a < Num.min d d0 by rewrite /a; lra.
have h2ad : 2 * a < d by apply: lt_le_trans h2a _; rewrite ge_min lexx.
have h2ad0 : 2 * a < d0.
  by apply: lt_le_trans h2a _; rewrite ge_min lexx orbT.
clearbody a.
have hcEq : hc = metric_local_lipschitz_continuous_whole
    (metric_lipschitz_is_local hu.2) := Prop_irrelevance _ _.
have hFinAe := @current_slice_plus_mass_finite_ae R h2 n j Full hFull u hu.2
  T hAd.1.
have hInt := @current_slice_plus_open_interval_upper_integral R h2 n j Full
  hFull u hu.2 T hAd.1 a (2 * a).
rewrite -hcEq in hFinAe hInt.
pose F := P `&` [set r | (M j (slice r) < +oo)%E].
have hPF : measure_almost_everywhere L1 F.
  have hX := measure_almost_everywhere_and hL1 hP hFinAe.
  exact: hX.
apply: contrapT=> hNo.
pose h := fun r : R => M j (slice r).
have hh0 r : (0 <= h r)%E := current_mass_nonnegative _.
pose nu := measure_with_density L1 (partial_function_total h).
have hDens : is_measure_density L1 (partial_function_total h) nu.
  exact: measure_with_density_laws.
have hNu : is_measure nu.
  have hAe : measure_almost_everywhere L1
      (partial_extended_nonnegative_locus (partial_function_total h)).
    apply: (@measure_almost_everywhere_mono R R L1 hL1 setT _ _
      (measure_almost_everywhere_true hL1))=> r _.
    by exists (h r); split.
  exact: (measure_with_density_is_measure hL1 hAe).
pose A := `]a, 2 * a[ `&` F.
pose c' := eta * a ^+ j.
have hc' : 0 < c' by rewrite mulr_gt0 // exprn_gt0.
have hLow r : A r -> (c'%:E <= h r)%E.
  move=> [hr [hPr hFr]].
  move: hr; rewrite /= in_itv /= => /andP [har hr2a].
  have hr0 : 0 < r := lt_trans ha har.
  have hrd : r < d := lt_trans hr2a h2ad.
  have hFinNum : M j (slice r) \is a fin_num.
    by rewrite ge0_fin_numE ?current_mass_nonnegative.
  have hBig : (eta%:E < ((r^-1) ^+ j)%:E * M j (slice r))%E.
    rewrite ltNge; apply/negP=> hle; apply: hNo.
    by exists r; split.
  move: hBig; rewrite /h -(fineK hFinNum) -EFinM !lte_fin lee_fin.
  move: (fine _)=> s hBig.
  have hrj : 0 < r ^+ j := exprn_gt0 _ hr0.
  have haj : a ^+ j <= r ^+ j by apply: lerXn2r; rewrite ?nnegrE ?ltW.
  rewrite -(ltr_pM2r hrj) exprVn mulrAC mulVf ?gt_eqF // mul1r in hBig.
  apply: (le_trans _ (ltW hBig)).
  by rewrite /c' ler_pM2l.
have hLowA := nonnegative_density_set_lower_bound hL1 hDens hh0 hc' hLow.
have hMeasA : (a%:E <= L1 A)%E.
  have haa : a <= 2 * a by lra.
  have hI := lebesgue_scalar_open_interval haa.
  have hCover : `]a, 2 * a[ `<=` A `|` ~` F.
    move=> r hr; case: (pselect (F r))=> hFr; [by left; split|by right].
  have := measure_union_le A (~` F) hL1.
  rewrite hPF adde0=> hU.
  have := measure_mono hL1 hCover; rewrite hI.
  have -> : 2 * a - a = a by ring.
  by move=> hle; exact: le_trans hle hU.
have hNuA : (nu A <= nu `]a, (2 * a)%R[)%E.
  by apply: (measure_mono hNu)=> r [].
have hTotal : (mu setT < +oo)%E.
  rewrite -(current_represented_mass_total hAd.1.1.1).
  exact: (normal_current_flat_finite_mass hAd.1).2.
have hBandNum : mu (band a (2 * a)) \is a fin_num.
  rewrite ge0_fin_numE ?(measure_nonnegative hm) //.
  exact: le_lt_trans (measure_mono hm (@subsetT _ _)) hTotal.
have hmbE := fineK hBandNum.
move: (fine _) hmbE=> mb hmbE.
pose c := ((2 * a) ^+ j.+1)^-1.
have hc0 : 0 < c by rewrite invr_gt0 exprn_gt0 // mulr_gt0 // ltr0n.
have hca : c' * a <= L * mb.
  rewrite -lee_fin !EFinM hmbE.
  apply: le_trans (lee_wpmul2l _ hMeasA) _; first by rewrite lee_fin ltW.
  apply: le_trans hLowA _; apply: le_trans hNuA _.
  by rewrite hDens; exact: hInt.
have hcm : c * mb <= e.
  rewrite -lee_fin EFinM hmbE.
  apply: le_trans (admissible_band_density_bound ha) _.
  by apply: hSmall=> //; rewrite mulr_gt0 // ltr0n.
have hcomb : c' * a * c <= L * e.
  apply: le_trans (ler_wpM2r (ltW hc0) hca) _.
  by rewrite -mulrA; apply: ler_wpM2l=> //; rewrite mulrC.
have hEq : c' * a * c = eta / q.
  have hca' : c' * a = eta * a ^+ j.+1.
    by rewrite /c' exprSr; ring.
  rewrite hca'.
  rewrite /c /q exprMn invfM.
  have hb : a ^+ j.+1 != 0 by rewrite expf_neq0 // gt_eqF.
  move: (a ^+ j.+1) (2 ^+ j.+1) hb=> b Q hb.
  by rewrite [Q^-1 * _]mulrC mulrA mulfK.
have hKey : L * e = eta / q * (L / (2 * (L + 1))).
  by rewrite /e invfM; ring.
rewrite hEq hKey -[X in X <= _]mulr1 ler_pM2l ?divr_gt0 // in hcomb.
rewrite ler_pdivlMr ?mulr_gt0 ?ltr0n // mul1r in hcomb.
lra.
Qed.
End AdmissibleSliceRadii.
