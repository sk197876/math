(** Allard and Almgren (1976), proof of 3(2)–(4), p. 90.
    Apply the integrated sphere-count bound to the actual extended
    cardinalities, including radii whose fibres are infinite. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology bigop cardinality set_interval ring lra.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureFiniteClosure MeasureSplit MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralComparison
  MeasureSubsetIntegral MeasureSubsetConstantIntegral MeasureRestrictionSupport MeasureNonnegativeLowerIntegral
  MeasurableExtendedRationalRays PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages PartialZeroExtension
  PartialExtendedOrderLoci RealSubsetIntegralGraph SummableRealFunctionUP SummableRealArithmetic TotalScalarCutoff
  LebesgueScalarMeasure EuclideanLebesgueBoxes NonnegativeSum NonnegativeSumCountable.
From Allard1976 Require Import SphereExtendedCount.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphereCountTwoPointRadii.
Variables (R : realType) (X : metricType R) (S : set X) (a : X).
Local Notation Y := (real_line_metric R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation fibre r := (S `&` [set x : X | mdist a x = r]).
Local Notation count r := (nonnegative_sum (fibre r) (fun _ => (1:R)%:E)).
Local Notation F := (partial_function_total (fun r : Y => (count r : extended_real_line R))).

Lemma allard_almgren_3_6_count_gap r : (2 < count r)%E -> (3 <= count r)%E.
Proof.
move=> above.
have finite_sum (G : {fset X}) : (\sum_(x <- G) (1:R)%:E)%E = (#|`G|%:R : R)%:E.
  by rewrite sumEFin big_seq_fsetE sumr_const cardT cardfE cardE -mulr_natl mulr1.
have [B [inside many]] : exists B : {fset X}, (forall x, x \in B -> fibre r x) /\ (2 < #|` B|)%N.
  apply: contrapT=> none.
  have bound : (count r <= 2)%E.
    apply: nonnegative_sum_least=> B inside.
    rewrite finite_sum lee_fin.
    change ((#|`B|%:R : R) <= (2%:R : R)).
    rewrite ler_nat.
    rewrite leqNgt; apply/negP=> many.
    by apply: none; exists B.
  by move: above; rewrite ltNge bound.
have bound := @nonnegative_finite_threshold_bound R X (fibre r) (fun _ => (1:R)%:E) B 1
  (fun x hx => conj (inside x hx) (lexx _)).
rewrite mulr1 in bound.
apply: le_trans _ bound.
rewrite lee_fin; change ((3%:R : R) <= (#|`B|%:R : R)).
by rewrite ler_nat.
Qed.

Lemma allard_almgren_3_6_count_two_fibre (r : Y) :
  count r = 2%E -> exists x y : X, x != y /\ fibre r = [set x; y].
Proof.
move=> value.
have finite : finite_set (fibre r).
  have h := @nonnegative_sum_threshold_finite R X (fibre r) (fun _ => (1:R)%:E) 1 ltr01
    (ltac:(by rewrite value ltry)).
  have same : (fibre r `&` [set _ : X | (1 <= (1:R)%:E)%E]) = fibre r.
    apply/seteqP; split=> x; first by move=> [].
    move=> fx; split; first exact: fx.
    exact: (lexx ((1:R)%:E)).
  by rewrite same in h.
pose P := fset_set (fibre r).
have carrier : [set` P] = fibre r := fset_setK finite.
have card_P : #|`P| = 2%N.
  have one0 : (0 <= (1:R)%:E)%E by rewrite lee_fin ler01.
  have sum := @nonnegative_sum_finite R X P (fun _ => (1:R)%:E) (fun _ _ => one0).
  have sum_value : (\sum_(x <- P) (1:R)%:E)%E = (#|`P|%:R : R)%:E.
    by rewrite sumEFin big_seq_fsetE sumr_const cardT cardfE cardE -mulr_natl mulr1.
  rewrite carrier value sum_value in sum.
  apply/eqP; rewrite -(@eqr_nat R).
  by apply/eqP; exact: esym (EFin_inj sum).
have P_nonempty : P != fset0 by apply/eqP=> eq; rewrite eq cardfs0 in card_P.
have /fset0Pn [x xP] := P_nonempty.
have remaining : #|`(P `\ x)%fset| = 1%N by move: card_P; rewrite (cardfsD1 x P) xP add1n; move=> [].
have /cardfs1P [y only] : #|`(P `\ x)%fset| == 1%N by rewrite remaining.
have y_rem : y \in (P `\ x)%fset by rewrite only inE.
have /fsetD1P [yx yP] := y_rem.
have equal : P = [fset x; y]%fset by rewrite -(fsetD1K xP) only.
exists x,y; split; first by rewrite eq_sym.
rewrite -carrier equal; apply/seteqP; split=> z.
- change (z \in [fset x; y]%fset -> z=x \/ z=y).
  by rewrite !inE=> /orP[/eqP ->|/eqP ->]; [left|right].
change (z=x \/ z=y -> z \in [fset x; y]%fset).
by rewrite !inE; case=> ->; rewrite eqxx ?orbT.
Qed.

Theorem allard_almgren_3_6_excess_count_measure (s w delta : R) :
  compact S -> 0 < s -> 0 <= delta ->
  measure_almost_everywhere_on L `]0,s[%classic [set r : Y | (2 <= count r)%E] ->
  is_measure_subset_integral L (`]0,s[%classic) F w%:E -> w <= (2+delta)*s ->
  (L [set r : Y | (0 < r < s)%R /\ (2 < count r)%E] <= (delta*s)%:E)%E.
Proof.
move=> compact_S s0 delta0 lower integral upper.
pose I := (`]0,s[%classic : set Y).
pose bad := (I `&` [set r : Y | (2 < count r)%E]).
have measured_I : measure_measurable L I := lebesgue_scalar_open_interval_measurable _ _.
have defined : measure_almost_everywhere L (partial_function_domain F).
  by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true LM.
have measured_count := @allard_almgren_3_6_actual_sphere_count_measurable R X S a compact_S.
have exceeds : measure_measurable L [set r : Y | (2 < count r)%E].
  have measurable_rays := (measurable_extended_rational_upper_rays_iff LM defined).1 measured_count.
  have at_two := measurable_rays (2%:R : rat).
  by rewrite partial_function_total_preimage ratr_nat in at_two.
have measured_bad := measure_measurable_intersection LM measured_I exceeds.
have bad_finite : L bad \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative LM bad)).
  have le_I : (L bad <= L I)%E := @measure_mono R Y L LM bad I (fun x hx => hx.1).
  apply: le_lt_trans le_I _.
  by rewrite /I lebesgue_scalar_open_interval ?ltW // subr0 ltry.
pose b := fine (L bad).
have b_value : b%:E = L bad := fineK bad_finite.
pose on_I := total_scalar_cutoff I (fun _ : Y => (2:R)).
pose on_bad := total_scalar_cutoff bad (fun _ : Y => (1:R)).
have int_I : is_measure_integral L (real_total_integrand on_I) (2*s)%:E.
  have h := @measure_nonnegative_constant_subset_integral R Y L I (2:R)%:E LM measured_I (ltac:(by rewrite lee_fin ler0n)).
  rewrite /I lebesgue_scalar_open_interval ?ltW // subr0 -EFinM in h.
  apply: (measure_integral_graph_equivalent _ h)=> r z.
  rewrite /on_I -(total_scalar_cutoff_integrand_graph I _ r z).
  by case: (pselect (I r))=> r_I; [rewrite !partial_function_zero_extension_on ?real_total_integrand_graph|rewrite !partial_function_zero_extension_off].
have int_bad : is_measure_integral L (real_total_integrand on_bad) b%:E.
  have h := @measure_nonnegative_constant_subset_integral R Y L bad (1:R)%:E LM measured_bad
    (ltac:(by rewrite lee_fin ler01)).
  rewrite mul1e -b_value in h.
  apply: (measure_integral_graph_equivalent _ h)=> r z.
  rewrite /on_bad -(total_scalar_cutoff_integrand_graph bad _ r z).
  by case: (pselect (bad r))=> r_bad; [rewrite !partial_function_zero_extension_on ?real_total_integrand_graph|rewrite !partial_function_zero_extension_off].
have sum := @real_total_integral_add R Y L LM _ _ (2*s) b int_I int_bad.
have below : measure_almost_everywhere L (partial_extended_le_locus
    (real_total_integrand (fun r => on_I r+on_bad r)) (partial_function_zero_extension 0%E I F)).
  have on_I_lower := (measure_almost_everywhere_on_implication L I _).1 lower.
  apply: (measure_almost_everywhere_mono LM _ on_I_lower)=> r enough.
  case: (pselect (I r))=> r_I.
  - exists (on_I r+on_bad r)%:E,(count r); split; first by rewrite real_total_integrand_graph.
    split; first by rewrite (partial_function_zero_extension_on _ _ _ r_I).
    rewrite /on_I (total_scalar_cutoff_on _ r_I).
    case: (pselect (bad r))=> r_bad.
    + rewrite /on_bad (total_scalar_cutoff_on _ r_bad) (_ : (2:R)+1=3); last by ring.
      exact: allard_almgren_3_6_count_gap r_bad.2.
    by rewrite /on_bad (total_scalar_cutoff_off _ r_bad) addr0; exact: enough r_I.
  have not_bad : ~ bad r by move=> [in_I _]; exact: r_I in_I.
  exists 0%E,0%E.
  by rewrite real_total_integrand_graph /on_I /on_bad (total_scalar_cutoff_off _ r_I)
    (total_scalar_cutoff_off _ not_bad) addr0 (partial_function_zero_extension_off _ _ _ r_I) lexx.
have bound := @measure_integral_monotone R Y L LM _ _ _ _ sum integral below.
have small : b <= delta*s.
  move: bound; rewrite lee_fin; move=> order.
  have all := le_trans order upper.
  rewrite mulrDl in all; lra.
change (L bad <= (delta*s)%:E)%E.
by rewrite -b_value lee_fin.
Qed.

Theorem allard_almgren_3_6_two_point_sphere_at_regular_radius_ae (s w delta : R) (P : set Y) :
  compact S -> 0 < s -> 0 <= delta -> delta < 1 ->
  measure_almost_everywhere_on L `]0,s[%classic [set r : Y | (2 <= count r)%E] ->
  is_measure_subset_integral L (`]0,s[%classic) F w%:E -> w <= (2+delta)*s ->
  measure_almost_everywhere L P ->
  exists (r : Y) (x y : X), (0 < r < s)%R /\ P r /\ x != y /\ fibre r = [set x; y].
Proof.
move=> compact_S s0 delta0 delta1 lower integral upper regular.
have small := @allard_almgren_3_6_excess_count_measure s w delta compact_S s0 delta0 lower integral upper.
pose I := (`]0,s[%classic : set Y).
pose enough := [set r : Y | P r /\ (I r -> (2 <= count r)%E)].
have regular_enough : measure_almost_everywhere L enough :=
  measure_almost_everywhere_and LM regular ((measure_almost_everywhere_on_implication L I _).1 lower).
have [r [radial [rP count_two]]] : exists r : Y, (0 < r < s)%R /\ P r /\ count r = 2%E.
  apply: contrapT=> none.
  have cover : I `<=` [set r : Y | (0 < r < s)%R /\ (2 < count r)%E] `|` (~` enough).
    move=> r in_interval.
    have radial : 0 < r < s by move: in_interval; rewrite /I set_itvoo.
    have [in_enough|outside] := pselect (enough r); last by right.
    have [rP r_lower] := in_enough.
    left; split=> //.
    rewrite lt_neqAle (r_lower in_interval) andbT; apply/eqP=> eq_two.
    by apply: none; exists r; exact: (conj radial (conj rP (esym eq_two))).
  have covered := measure_binary_cover LM cover.
  have interval_volume : L I = s%:E.
    by rewrite /I lebesgue_scalar_open_interval ?ltW // subr0.
  rewrite regular_enough adde0 interval_volume in covered.
  have impossible := le_trans covered small.
  have less : delta*s < s by rewrite -[ltRHS]mul1r ltr_pM2r.
  by move: impossible; rewrite lee_fin => order; move: (lt_le_trans less order); rewrite ltxx.
have [x [y [distinct pair]]] := allard_almgren_3_6_count_two_fibre count_two.
by exists r,x,y.
Qed.

Local Lemma allard_almgren_3_6_pointwise_to_ae_lower s :
  (forall r : Y, (0 < r < s)%R -> (2 <= count r)%E) ->
  measure_almost_everywhere_on L `]0,s[%classic [set r : Y | (2 <= count r)%E].
Proof.
move=> lower; apply/(measure_almost_everywhere_on_implication L _ _).
apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> r _ r_I.
exact: lower r (ltac:(by move: r_I; rewrite set_itvoo)).
Qed.

Theorem allard_almgren_3_6_actual_two_point_radii (s w delta : R) :
  compact S -> 0 < s -> 0 <= delta -> (forall r : Y, (0 < r < s)%R -> (2 <= count r)%E) ->
  is_measure_subset_integral L (`]0,s[%classic) F w%:E -> w <= (2+delta)*s ->
  (L [set r : Y | (0 < r < s)%R /\ (2 < count r)%E] <= (delta*s)%:E)%E /\
  (delta < 1 -> exists r : Y, (0 < r < s)%R /\ count r = 2%E).
Proof.
move=> compact_S s0 delta0 lower integral upper.
have lower_ae := allard_almgren_3_6_pointwise_to_ae_lower lower.
split; first exact: (@allard_almgren_3_6_excess_count_measure s w delta compact_S s0 delta0 lower_ae integral upper).
move=> delta1.
have [r [x [y [radial [_ [distinct pair]]]]]] := @allard_almgren_3_6_two_point_sphere_at_regular_radius_ae s w delta setT
  compact_S s0 delta0 delta1 lower_ae integral upper (measure_almost_everywhere_true LM).
exists r; split=> //.
pose A := [fset x; y]%fset.
have equal : fibre r = [set` A].
  rewrite pair; apply/seteqP; split=> z.
  - by change (z=x \/ z=y -> z \in A); rewrite /A !inE; case=> ->; rewrite eqxx ?orbT.
  by change (z \in A -> z=x \/ z=y); rewrite /A !inE => /orP[/eqP ->|/eqP ->]; [left|right].
have one0 : (0 <= (1:R)%:E)%E by rewrite lee_fin ler01.
have sum_A : (\sum_(z <- A) (1:R)%:E)%E = (#|`A|%:R : R)%:E.
  by rewrite sumEFin big_seq_fsetE sumr_const cardT cardfE cardE -mulr_natl mulr1.
rewrite equal (@nonnegative_sum_finite R X A (fun _ => (1:R)%:E) (fun _ _ => one0)).
by rewrite sum_A /A cardfs2 distinct.
Qed.

Theorem allard_almgren_3_6_two_point_sphere_at_regular_radius (s w delta : R) (P : set Y) :
  compact S -> 0 < s -> 0 <= delta -> delta < 1 ->
  (forall r : Y, (0 < r < s)%R -> (2 <= count r)%E) ->
  is_measure_subset_integral L (`]0,s[%classic) F w%:E -> w <= (2+delta)*s ->
  measure_almost_everywhere L P ->
  exists (r : Y) (x y : X), (0 < r < s)%R /\ P r /\ x != y /\ fibre r = [set x; y].
Proof.
move=> compact_S s0 delta0 delta1 lower integral upper regular.
exact: (@allard_almgren_3_6_two_point_sphere_at_regular_radius_ae s w delta P compact_S s0 delta0 delta1
  (allard_almgren_3_6_pointwise_to_ae_lower lower) integral upper regular).
Qed.

End SphereCountTwoPointRadii.
