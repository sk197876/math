(** O'Neil (1963), Corollary 1.6, p. 134.
    Pass to the positive tail in the finite-interval integration
    by parts and cancel the lower endpoint product. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal set_interval ring lra.
From Federer Require Import ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureIntegralUniqueness MeasureSubsetIntegral PartialFunctionUP PartialZeroExtension
  SummableRealFunctionUP SummableRealArithmetic SummableIncreasingCutoffTails SummableIncreasingLimits TotalScalarCutoff
  LatticeL1ApproximationLaws
  LebesgueScalarMeasure EuclideanLebesgueBoxes.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedPositiveDensity
  RearrangedPrimitive RearrangedProductAtInfinity RearrangedAveragesIntegrationByParts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedAveragesTailIdentity.
Variables (R : realType) (X Y : choiceType) (mu : set X -> \bar R) (nu : set Y -> \bar R).
Variables (f : X -> R) (g : Y -> R) (a : R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation A := (@oneil_1_2_rearranged_average R X mu f).
Local Notation B := (@oneil_1_2_rearranged_average R Y nu g).
Local Notation F t := (fine (A t)).
Local Notation G t := (fine (B t)).
Local Notation fstar t := (fine (@oneil_1_5_positive_rearranged_density R X mu f t)).
Local Notation gstar t := (fine (@oneil_1_5_positive_rearranged_density R Y nu g t)).
Local Notation S := [set t : R | a < t].
Local Notation H t := (t*(F t*G t)).
Local Notation I := (total_scalar_cutoff S (fun t => F t*gstar t)).
Local Notation J := (total_scalar_cutoff S (fun t => (F t-fstar t)*G t)).
Local Notation size n := (n.+1%:R:R).
Local Notation E n := (`[-size n,size n]%classic : set R).

Theorem oneil_1_6_rearranged_averages_tail_identity (i j : R) :
  is_measure mu -> is_measure nu ->
  (forall v, measure_measurable mu [set x | v < `|f x|]) ->
  (forall v, measure_measurable nu [set y | v < `|g y|]) ->
  0 < a -> (A a < +oo)%E -> (B a < +oo)%E ->
  is_measure_summable L (real_total_integrand (total_scalar_cutoff S (fun t => F t*G t))) ->
  is_measure_integral L (real_total_integrand I) i%:E ->
  is_measure_integral L (real_total_integrand J) j%:E ->
  H a+i=j.
Proof.
move=> measure_mu measure_nu levels_f levels_g a0 finite_A finite_B product integral_I integral_J.
have [f_finite f_density] := @oneil_1_2_finite_average_and_density R X mu f a measure_mu levels_f a0 finite_A.
have [g_finite g_density] := @oneil_1_2_finite_average_and_density R Y nu g a measure_nu levels_g a0 finite_B.
have f_bounds t : 0 < t -> 0 <= fstar t <= F t.
  move=> t0; apply/andP; split.
  - by apply: fine_ge0; rewrite /oneil_1_5_positive_rearranged_density t0; exact: oneil_1_2_rearrangement_nonnegative.
  have compare := @oneil_1_2_rearrangement_below_average R X mu f t t0.
  have eq : @oneil_1_5_positive_rearranged_density R X mu f t = @oneil_1_2_rearrangement R X mu f t.
    by rewrite /oneil_1_5_positive_rearranged_density t0.
  by rewrite -eq -(fineK (f_density t)) -(fineK (f_finite t t0)) lee_fin in compare.
have g_bounds t : 0 < t -> 0 <= gstar t <= G t.
  move=> t0; apply/andP; split.
  - by apply: fine_ge0; rewrite /oneil_1_5_positive_rearranged_density t0; exact: oneil_1_2_rearrangement_nonnegative.
  have compare := @oneil_1_2_rearrangement_below_average R Y nu g t t0.
  have eq : @oneil_1_5_positive_rearranged_density R Y nu g t = @oneil_1_2_rearrangement R Y nu g t.
    by rewrite /oneil_1_5_positive_rearranged_density t0.
  by rewrite -eq -(fineK (g_density t)) -(fineK (g_finite t t0)) lee_fin in compare.
have I0 t : 0 <= I t.
  case: (pselect (S t))=> at_t; last by rewrite (total_scalar_cutoff_off _ at_t).
  have t0 := lt_trans a0 at_t.
  rewrite (total_scalar_cutoff_on _ at_t); apply: mulr_ge0; last exact: (andP (g_bounds t t0)).1.
  exact: le_trans (andP (f_bounds t t0)).1 (andP (f_bounds t t0)).2.
have J0 t : 0 <= J t.
  case: (pselect (S t))=> at_t; last by rewrite (total_scalar_cutoff_off _ at_t).
  have t0 := lt_trans a0 at_t.
  rewrite (total_scalar_cutoff_on _ at_t); apply: mulr_ge0; first by rewrite subr_ge0; exact: (andP (f_bounds t t0)).2.
  exact: le_trans (andP (g_bounds t t0)).1 (andP (g_bounds t t0)).2.
have measured n : measure_measurable L (E n) := lebesgue_scalar_segment_measurable _ _.
have nested m n : (m <= n)%N -> E m `<=` E n.
  move=> mn t; rewrite !set_itvcc=> /andP[lower upper].
  have size_le : size m <= size n by rewrite ler_nat.
  apply/andP; split; last exact: le_trans upper size_le.
  by apply: le_trans _ lower; rewrite lerN2.
have cover : measure_almost_everywhere L [set t | exists n, E n t].
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
  exists (Num.bound `|t|).
  have bound : `|t| <= size (Num.bound `|t|).
    by apply: le_trans (ltW (archi_boundP (normr_ge0 t))) _; rewrite ler_nat leqnSn.
  by rewrite set_itvcc; move: bound; rewrite ler_norml.
have tails (P : R -> R) m : (forall t, 0 <= P t) -> is_measure_integral L (real_total_integrand P) m%:E ->
    exists v : nat -> R,
      (forall n, is_measure_integral L (real_total_integrand (total_scalar_cutoff (~` E n) P)) (v n)%:E) /\
      forall eps, 0 < eps -> exists N, forall n, (N <= n)%N -> 0 <= v n < eps.
  move=> nonnegative actual.
  have covered : measure_almost_everywhere L [set t | P t=0 \/ exists n, E n t].
    by apply: (measure_almost_everywhere_mono LM _ cover)=> t inside; right.
  have [v [values small]] := @summable_increasing_cutoff_tails R R L LM P m (fun n => E n) nonnegative actual measured nested covered.
  exists v; split=> // e ep.
  have [N bound] := small e ep; exists N=> n large; apply/andP; split; last exact: bound n large.
  rewrite -lee_fin; apply: (@summable_total_integral_le_almost R R L LM _ _ _ _ (@real_total_zero_integral R R L LM) (values n)).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
  change (is_true (0 <= total_scalar_cutoff (~` E n) P t)).
  case: (pselect ((~` E n) t))=> outside.
  - by rewrite (total_scalar_cutoff_on _ outside); exact: nonnegative.
  by rewrite (total_scalar_cutoff_off _ outside).
have [u [tail_I small_I]] := tails I i I0 integral_I.
have [v [tail_J small_J]] := tails J j J0 integral_J.
have boundary := @oneil_1_6_rearranged_averages_boundary R X Y mu nu f g a
  measure_mu measure_nu levels_f levels_g a0 finite_A finite_B product.
have cut_value n : a < size n -> i-j-(u n-v n)=H (size n)-H a.
  move=> a_b.
  pose b := size n.
  pose C := (`[a,b]%classic : set R).
  pose h t := F t*gstar t-(F t-fstar t)*G t.
  pose rest t := total_scalar_cutoff (~` E n) I t-total_scalar_cutoff (~` E n) J t.
  have int_rest := @real_total_integral_subtract R R L LM _ _ _ _ (tail_I n) (tail_J n).
  have int_difference := @real_total_integral_subtract R R L LM _ _ _ _ integral_I integral_J.
  have cut := @real_total_integral_subtract R R L LM _ _ _ _ int_difference int_rest.
  have exact_cut := @oneil_1_6_rearranged_averages_integration_by_parts R X Y mu nu f g a b
    measure_mu measure_nu levels_f levels_g a0 a_b finite_A finite_B.
  have outside_endpoint : measure_almost_everywhere L (~` [set a]).
    by rewrite /measure_almost_everywhere setCK; exact: lebesgue_scalar_singleton.
  have agree : measure_almost_equal L (real_total_integrand (fun t => I t-J t-rest t))
      (partial_function_zero_extension (0 : extended_real_line R) C (real_total_integrand h)).
    apply: (measure_almost_everywhere_mono LM _ outside_endpoint)=> t off_a.
    case: (pselect (E n t))=> at_E.
    - have rest_zero : rest t=0.
        rewrite /rest !total_scalar_cutoff_off ?subrr //; by move=> outside; exact: outside at_E.
      case: (pselect (S t))=> at_S.
      + have at_C : C t.
          move: at_E; rewrite /C /b !set_itvcc=> /andP[_ upper]; apply/andP; split; last exact upper.
          exact: ltW at_S.
        exists (h t)%:E; split.
        * by rewrite real_total_integrand_graph rest_zero subr0 !(total_scalar_cutoff_on _ at_S).
        apply/(partial_function_zero_extension_on _ _ _ at_C); by apply/real_total_integrand_graph.
      have off_C : ~ C t.
        rewrite /C set_itvcc=> /andP[at_le _]; apply: at_S.
        rewrite /S /mkset lt_neqAle eq_sym at_le andbT; apply/eqP=> eq; exact: off_a eq.
      exists 0%E; split.
      + by rewrite real_total_integrand_graph rest_zero !(total_scalar_cutoff_off _ at_S) subrr subr0.
      by apply/(partial_function_zero_extension_off _ _ _ off_C).
    have off_C : ~ C t.
      rewrite /C /b set_itvcc=> /andP[at_le tb]; apply: at_E.
      rewrite set_itvcc; apply/andP; split=> //.
      have lower : -size n <= 0 by rewrite oppr_le0 ler0n.
      exact: le_trans lower (le_trans (ltW a0) at_le).
    exists 0%E; split.
    - have on_rest : (~` E n) t := at_E.
      by rewrite real_total_integrand_graph /rest !(total_scalar_cutoff_on _ on_rest) subrr.
    by apply/(partial_function_zero_extension_off _ _ _ off_C).
  exact: EFin_inj (measure_integral_unique (measure_integral_almost_equal LM cut agree) exact_cut).
apply/eqP; apply: contraT=> unequal.
pose e := `|H a+i-j|/4.
have gap0 : 0 < `|H a+i-j| by rewrite normr_gt0 subr_eq0.
have e0 : 0 < e by rewrite /e divr_gt0 ?ltr0n.
have [d [ad small_H]] := boundary e e0.
have [N small_u] := small_I e e0.
have [M small_v] := small_J e e0.
pose n := maxn (maxn N M) (Num.bound d).
have d0 := lt_trans a0 ad.
have db : d <= size n.
  apply: le_trans (ltW (archi_boundP (ltW d0))) _.
  by rewrite ler_nat; exact: leq_trans (leq_maxr _ _) (leqnSn _).
have a_b := lt_le_trans ad db.
have H_small : H (size n) <= e := small_H (size n) db.
have H0 : 0 <= H (size n).
  have b0 := lt_trans a0 a_b.
  have F0 := le_trans (andP (f_bounds (size n) b0)).1 (andP (f_bounds (size n) b0)).2.
  have G0 := le_trans (andP (g_bounds (size n) b0)).1 (andP (g_bounds (size n) b0)).2.
  exact: mulr_ge0 (ltW b0) (mulr_ge0 F0 G0).
have /andP[u0 u_e] := small_u n (leq_trans (leq_maxl _ _) (leq_maxl _ _)).
have /andP[v0 v_e] := small_v n (leq_trans (leq_maxr _ _) (leq_maxl _ _)).
have equal := cut_value n a_b.
have growth : H a+i-j=H (size n)+u n-v n by lra.
have bound : `|H a+i-j| <= H (size n)+u n+v n.
  rewrite growth; apply: le_trans (ler_normD _ _) _.
  by rewrite normrN !ger0_norm ?addr_ge0.
have e_size : e+e+e < `|H a+i-j| by rewrite /e; lra.
have too_small : H (size n)+u n+v n < `|H a+i-j| by apply: lt_trans _ e_size; lra.
by move: (le_lt_trans bound too_small); rewrite ltxx.
Qed.

End RearrangedAveragesTailIdentity.
