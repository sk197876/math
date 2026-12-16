(** Allard--Almgren (1976), proof of 3(2)--(4), p. 90.
    The lower count of two and the integral bound (6)
    force spheres with exactly two support points to
    occupy almost the whole interval at a good centre. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval ring lra.
From Federer Require Import LebesgueScalarMeasure EuclideanLebesgueBoxes MeasureUP MeasureBasic MeasureRestriction
  MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralComparison FiniteMeasureBoundedNorm MeasureSubsetIntegral MeasureSubsetConstantIntegral
  RealSubsetIntegralGraph RestrictedIntegralIdentity PartialZeroExtension PartialExtendedOrderLoci TotalScalarCutoff
  SummableRealFunctionUP SummableRealArithmetic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoPointSphereRadii.
Variable R : realType.
Variables (count : R -> nat) (s delta w : R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation I := [set r : R | 0 < r < s].
Local Notation bad := [set r : R | I r /\ (2 < count r)%N].
Local Notation mu := (measure_restrict Leb I).
Local Notation number := (fun r : R => ((count r)%:R : R)).

Theorem allard_almgren_3_6_two_point_radii :
  0 < s -> 0 <= delta -> measure_measurable Leb bad ->
  (forall r, I r -> (2 <= count r)%N) ->
  is_measure_subset_integral Leb I (real_total_integrand number) w%:E -> w <= (2+delta)*s ->
  (Leb bad <= (delta*s)%:E)%E /\ (delta < 1 -> exists r, I r /\ count r = 2%N).
Proof.
move=> s0 delta0 measured_bad count_lower integral_count upper.
have measure_Leb := lebesgue_scalar_is_measure R.
have interval : I = (`]0,s[%classic) by apply/seteqP; split=> r; rewrite set_itvoo.
have measured_I : measure_measurable Leb I.
  by rewrite interval; exact: lebesgue_scalar_open_interval_measurable.
have measure_mu := measure_restrict_is_measure measure_Leb I.
have volume : mu setT = s%:E.
  by rewrite /measure_restrict setIT interval lebesgue_scalar_open_interval ?ltW // subr0.
have integral := (@restricted_integral_zero_extension_iff R R Leb measure_Leb I _ _ measured_I).2 integral_count.
have bad_measured := @measure_restrict_measurable R R Leb I bad measured_bad.
have bad_mu : mu bad = Leb bad.
  rewrite /measure_restrict; congr (Leb _); apply/seteqP; split=> r.
  - by move=> [_ b].
  by move=> b; split; first exact b.1.
have bad_upper := @measure_mono R R mu measure_mu bad setT (subsetT _).
have bad_finite : mu bad \is a fin_num.
  rewrite ge0_fin_numE ?measure_nonnegative //.
  by apply: le_lt_trans bad_upper _; rewrite volume ltry.
pose m := fine (mu bad).
have m_value : m%:E = mu bad := fineK bad_finite.
pose indicator := total_scalar_cutoff bad (fun _ : R => (1:R)).
have I_ind : is_measure_integral mu (real_total_integrand indicator) m%:E.
  have h := @measure_nonnegative_constant_subset_integral R R mu bad (1:R)%:E measure_mu bad_measured
    ltac:(by rewrite lee_fin ler01).
  rewrite mul1e -m_value in h.
  apply: (@real_subset_integral_total R R mu bad (fun _ => 1) indicator m%:E
    (@total_scalar_cutoff_on R R bad _) (@total_scalar_cutoff_off R R bad _)).1.
  apply: (measure_integral_graph_equivalent _ h)=> r z.
  case: (pselect (bad r))=> br.
  - by rewrite !partial_function_zero_extension_on // real_total_integrand_graph.
  by rewrite !partial_function_zero_extension_off.
have I_two : is_measure_integral mu (real_total_integrand (fun _ : R => (2:R))) (2*s)%:E.
  have h := @finite_measure_constant_integral R R mu measure_mu s (2:R) volume.
  by apply: (measure_integral_graph_equivalent _ h)=> r z; rewrite real_total_integrand_graph.
have sum := @real_total_integral_add R R mu measure_mu _ _ (2*s) m I_two I_ind.
have on_I := @measure_restrict_outside_null R R Leb measure_Leb I (~` I) (fun _ h => h).
have point : measure_almost_everywhere mu (partial_extended_le_locus
  (real_total_integrand (fun r => 2+indicator r)) (real_total_integrand number)).
  apply: (@measure_almost_everywhere_mono R R mu measure_mu _ _ _ on_I)=> r Ir.
  exists ((2+indicator r)%:E), ((number r)%:E).
  rewrite !real_total_integrand_graph lee_fin; split=> //; split=> //.
  case: (pselect (bad r))=> in_bad.
  - rewrite /indicator total_scalar_cutoff_on //.
    have three : (2:R)+1 = (3%:R:R) by rewrite natr1.
    by rewrite three /number ler_nat; exact: in_bad.2.
  by rewrite /indicator total_scalar_cutoff_off // addr0 ler_nat; exact: (count_lower r Ir).
have order := @measure_integral_monotone R R mu measure_mu _ _ _ _ sum integral point.
rewrite lee_fin in order.
have small : m <= delta*s.
  have combined := le_trans order upper.
  rewrite [((2+delta)*s)]mulrDl in combined.
  lra.
split; first by rewrite -bad_mu -m_value lee_fin.
move=> delta1.
apply: contrapT=> no_two.
have equal : bad = I.
  apply/seteqP; split=> r; first by move=> [Ir _].
  move=> Ir; split=> //.
  rewrite ltn_neqAle count_lower // andbT; apply/eqP=> eq_two.
  by apply: no_two; exists r; split; last exact: esym eq_two.
have eq_mass : mu bad = mu setT by rewrite equal /measure_restrict setIid setIT.
have m_s : m = s by apply: EFin_inj; rewrite m_value eq_mass volume.
have less : delta*s < s by rewrite -[ltRHS]mul1r ltr_pM2r.
by rewrite m_s in small; move: (lt_le_trans less small); rewrite ltxx.
Qed.

End TwoPointSphereRadii.
