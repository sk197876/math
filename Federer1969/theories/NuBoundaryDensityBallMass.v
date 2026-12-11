(** Federer (1969), 4.2.15, pp. 411--412, modulo nu on p. 431:
    ball masses are a nondecreasing real function, and the p. 429
    slice integral controls every strict interval. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  IsotropyGroupTopology
  GrassmannAbbreviations EuclideanInnerProduct CurrentDomain CurrentSpaces
  CurrentBoundary CurrentSlicesUP CurrentSliceMonotoneIntegral
  IntegralCurrentClassesUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  RadonMeasureUP EuclideanLebesgueBoxes LebesgueScalarMeasure
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  PartialExtendedOrderLoci MeasureUpperIntegralMonotone
  MeasureIntegralUniqueness
  MeasureIntegralUP MeasureIntegralBounds MeasureSubsetIntegral
  MeasureFiniteCharacteristicIntegral FlatChainsModNuSplitDifference
  CharacteristicFunctionUP CharacteristicFunctionSealed SummableRealFunctionUP
  ExtendedRealOrderTopology FlatChainsModNuCongruence FlatChainsModNuMass
  FlatChainsModNuSplit BoundaryRectifiabilityBallSlice
  NuBoundaryDensityBallSlices.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryDensityBallMass.
Variable R : realType.
Local Notation L1 := (@lebesgue_scalar_measure R).

(** Source for [nu_boundary_density_slice_band_lower]: the lower
    interval comparison in the proof of Federer 4.2.15, pp. 411--412,
    starting from the upper integral on p. 429. *)
Local Lemma nu_boundary_density_slice_band_lower (u : R -> \bar R) (a b c : R) :
  0 < c -> (forall r, (0 <= u r)%E) ->
  measure_almost_everywhere_on L1 `]a,b[ [set r | (c%:E <= u r)%E] ->
  (c%:E * L1 `]a,b[ <= measure_subset_upper_integral L1 `]a,b[
    (partial_function_total u))%E.
Proof.
move=> hc _ hLower.
pose A := [set r : real_line_metric R | r \in (`]a,b[)].
pose chi := @CharacteristicFunction.value R (real_line_metric R) A.
have hChi := @CharacteristicFunction.laws R (real_line_metric R) A.
have hm := @lebesgue_scalar_is_measure R.
pose w := real_total_integrand (fun x => c * chi x).
pose W := partial_function_zero_extension (0 : extended_real_line R)
  A (partial_function_total u).
have hI : is_measure_integral L1 w (c%:E * L1 A)%E :=
  @measure_positive_characteristic_integral R (real_line_metric R) L1 hm
    A chi c hChi (lebesgue_scalar_open_interval_measurable a b) hc.
have hW : measure_almost_everywhere L1 (partial_extended_le_locus w W).
  apply: (measure_almost_everywhere_mono hm _
    ((measure_almost_everywhere_on_implication _ _ _).1 hLower))=> x hA.
  case: (pselect (A x))=> hx.
    exists c%:E, (u x); split.
      by rewrite /w /chi real_total_integrand_graph
        (characteristic_on_set hChi hx) mulr1.
    split; last exact: hA hx.
    by apply/partial_function_zero_extension_graph; left.
  exists 0%E, 0%E; split.
    by rewrite /w /chi real_total_integrand_graph
      (characteristic_off_set hChi hx) mulr0.
  split; last exact: lexx.
  by apply/partial_function_zero_extension_graph; right.
have hLe := @measure_upper_integral_monotone R (real_line_metric R)
  L1 hm w W hW.
have eI := measure_upper_integral_unique
  (measure_upper_integral_specification L1 w) hI.2.1.
by rewrite eI /W in hLe.
Qed.

Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation gif p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation VV p := (@nu_variation R h2 n Full hFull nu p).
Local Notation part p := (@nu_split_part R h2 n Full hFull nu p).
Variable j : nat.
Variable T : C j.+1.
Hypothesis hT : gif j.+1 T.
Hypothesis hM : (Mnu j.+1 T < +oo)%E.
Variable a : X.
Local Notation u := (ball_distance a).
Local Notation Ball r := (@current_slice_closed_sublevel R n Full u r).
Local Notation Z r := (part j.+1 (Ball r) T).
Local Notation mu := (VV j.+1 T).

(** Source for [nu_boundary_density_ball_mass]: the real function f(r)
    of Federer 4.2.15, p. 411, with actual modular variation. *)
Definition nu_boundary_density_ball_mass (r : R) : R := fine (mu (Ball r)).
Local Notation f := nu_boundary_density_ball_mass.

(** Source for [nu_boundary_density_ball_mass_value]: the finite numeric
    value of the ball mass in Federer 4.2.15, p. 411. *)
Lemma nu_boundary_density_ball_mass_value r : mu (Ball r) = (f r)%:E.
Proof.
have [hm [_ ht]] := nu_variation_total hT hM.
symmetry; rewrite /f fineK // ge0_fin_numE ?measure_nonnegative //.
by apply: le_lt_trans (measure_mono hm (subsetT _)) _; rewrite ht.
Qed.

(** Source for [nu_boundary_density_ball_mass_monotone]: the ball
    masses of Federer 4.2.15, p. 411, are nondecreasing and positive
    precisely when their real values are positive. *)
Lemma nu_boundary_density_ball_mass_monotone r s : r <= s -> f r <= f s.
Proof.
move=> hrs; rewrite -lee_fin -!nu_boundary_density_ball_mass_value.
apply: (@measure_mono R UT (VV j.+1 T) (nu_variation_total hT hM).1
  (Ball r) (Ball s))=> x hx.
exact: le_trans hx hrs.
Qed.

(** Source for [nu_boundary_density_ball_band_slope]: the p. 429
    modular slice integral is at most the increase in ball masses
    on a strict interval, supporting the selection in 4.2.15. *)
Lemma nu_boundary_density_ball_band_slope (hB : cong j (bd j T) 0)
    (s t c : R) : s < t -> 0 < c ->
  measure_almost_everywhere_on L1 `]s,t[
    [set r | (c%:E <= Mnu j (bd j (Z r)))%E] ->
  c * (t - s) <= f t - f s.
Proof.
move=> hst hc hLower.
have hstE : (s%:E < t%:E)%E by rewrite lte_fin.
have hI := @nu_boundary_density_ball_coarea R h2 n nu j T hT hM hB a
  s%:E t%:E hstE.
have eI : current_slice_monotone_extended_interval s%:E t%:E =
    [set r : R | r \in (`]s,t[)].
  by apply/seteqP; split=> x; rewrite /current_slice_monotone_extended_interval
    /= !lte_fin in_itv.
rewrite eI in hI.
have hDown := nu_boundary_density_slice_band_lower hc
  (fun r => @nu_mass_ge0 R h2 n Full hFull nu j (bd j (Z r))) hLower.
rewrite (lebesgue_scalar_open_interval (ltW hst)) -EFinM in hDown.
rewrite -lee_fin; apply: le_trans hDown _; apply: le_trans hI _.
have [hm [hr ht]] := nu_variation_total hT hM.
have hC : closed (Ball s).
  apply: preimage_closed (@closed_le R s) => x _.
  exact: (@continuous_comp UT _ _ set_val u x
    (@set_type_val_continuous _ _ x) (@ball_distance_continuous R n a _)).
have hBs := nu_radon_closed_measurable hr (closed_openC hC).
have hSplit := hBs (Ball t).
have e : Ball t `&` Ball s = Ball s.
  apply/seteqP; split=> [x [_ hx] //|x hx]; split=> //.
  exact: le_trans hx (ltW hst).
rewrite e !nu_boundary_density_ball_mass_value in hSplit.
rewrite EFinB hSplit addeAC subee // add0e.
apply: (measure_mono hm) => x hx.
move: hx; rewrite /current_slice_monotone_extended_band /= !lte_fin.
move=> /andP [hsx hxt]; split.
  exact: ltW hxt.
by rewrite /current_slice_closed_sublevel /= leNgt hsx.
Qed.
End NuBoundaryDensityBallMass.
