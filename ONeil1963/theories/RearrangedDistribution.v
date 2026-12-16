(** O'Neil (1963), Definition 1.2, p. 130. The decreasing
    rearrangement on the positive half-line has the same distribution
    as the original function. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology num_normedtype ring set_interval cardinality.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure MeasureCountableClosure
  MeasureAlmostBasic LebesgueScalarMeasure EuclideanLebesgueBoxes.
From ONeil1963 Require Import DistributionRearrangement RearrangedSuperlevels.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedDistribution.
Variable R : realType.
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation lower v := [set x : R | 0 < x /\ (x%:E < v)%E].
Local Notation upper v := [set x : R | 0 < x /\ (x%:E <= v)%E].

Local Lemma finite_initial_interval (v : R) : 0 <= v -> Leb (lower v%:E) = v%:E.
Proof.
move=> v0.
have same : lower v%:E = [set x : R | x \in `]0,v[].
  apply/seteqP; split=> x.
  - move=> [x0 xv]; rewrite lte_fin in xv.
    change (is_true (x \in `]0,v[)); by rewrite in_itv /= x0 xv.
  move=> inside.
  move: inside; rewrite /mkset in_itv /= => /andP[x0 xv].
  by split; [|rewrite lte_fin].
by rewrite same lebesgue_scalar_open_interval // subr0.
Qed.

Local Lemma finite_initial_closed_right (v : R) : 0 <= v -> Leb (upper v%:E) = v%:E.
Proof.
move=> v0.
have measure_Leb := lebesgue_scalar_is_measure R.
have included : lower v%:E `<=` upper v%:E by move=> x [x0 lt_v]; split=> //; exact: ltW.
have first := @measure_mono R R Leb measure_Leb _ _ included.
have cover : upper v%:E `<=` (lower v%:E) `|` [set v].
  move=> x [x0 xv]; move: xv; rewrite lee_fin le_eqVlt=> /orP[/eqP ->|xv]; first by right.
  by left; split; [|rewrite lte_fin].
have last := @measure_binary_cover R R Leb measure_Leb _ _ _ cover.
rewrite lebesgue_scalar_singleton adde0 (finite_initial_interval v0) in first last.
by apply/eqP; rewrite eq_le last first.
Qed.

Local Lemma infinite_initial_interval : Leb (lower +oo%E) = +oo%E.
Proof.
have measure_Leb := lebesgue_scalar_is_measure R.
have all_size v : 0 <= v -> (v%:E <= Leb (lower +oo%E))%E.
  move=> v0; rewrite -(finite_initial_interval v0).
  apply: (@measure_mono R R Leb measure_Leb)=> x [x0 _].
  by split; [|rewrite ltry].
case mass: (Leb (lower +oo%E))=> [v| |] //.
- have nonnegative := measure_nonnegative measure_Leb (lower +oo%E).
  rewrite mass lee_fin in nonnegative.
  have greater := all_size (v+1) (addr_ge0 nonnegative ler01).
  have strict : v < v+1 by rewrite ltrDl ltr01.
  by rewrite mass lee_fin leNgt strict in greater.
by have := all_size 0 (lexx 0); rewrite mass.
Qed.

Lemma oneil_1_2_initial_interval (v : \bar R) :
  (0 <= v)%E -> Leb (lower v) = v.
Proof.
case: v=> [v| |] positive.
- by apply: finite_initial_interval; move: positive; rewrite lee_fin.
- exact: infinite_initial_interval.
by move: positive.
Qed.

Theorem oneil_1_2_rearranged_distribution (X : choiceType) (mu : set X -> \bar R) (f : X -> R) (a : R) :
  is_measure mu -> (forall t, measure_measurable mu [set x | t < `|f x|]) -> 0 <= a ->
  Leb [set s : R | 0 < s /\ (a%:E < oneil_1_2_rearrangement mu f s)%E] = oneil_1_2_distribution mu f a.
Proof.
move=> measure_mu measurable a0.
pose value := oneil_1_2_distribution mu f a.
pose E := [set s : R | 0 < s /\ (a%:E < oneil_1_2_rearrangement mu f s)%E].
have bound s := @oneil_1_2_rearranged_superlevel_bounds R X mu f measure_mu measurable a s a0.
have from : lower value `<=` E by move=> s [positive inside]; split=> //; exact: (bound s).1.
have into : E `<=` upper value by move=> s [positive inside]; split=> //; exact: (bound s).2.
have measure_Leb := lebesgue_scalar_is_measure R.
have lo := @measure_mono R R Leb measure_Leb _ _ from.
have hi := @measure_mono R R Leb measure_Leb _ _ into.
have positive := measure_nonnegative measure_mu [set x | a < `|f x|].
change (is_true (0 <= value)%E) in positive.
change (Leb E = value).
case mass: value positive lo hi=> [v| |] positive lo hi.
- rewrite lee_fin in positive.
  rewrite (finite_initial_interval positive) in lo.
  rewrite (finite_initial_closed_right positive) in hi.
  by apply/eqP; rewrite eq_le hi lo.
- by rewrite infinite_initial_interval in lo; apply/eqP; rewrite eq_le leey lo.
by move: positive.
Qed.

Theorem oneil_1_2_truncated_rearranged_distribution
    (X : choiceType) (mu : set X -> \bar R) (f : X -> R) (a t : R) :
  is_measure mu -> (forall v, measure_measurable mu [set x | v < `|f x|]) ->
  0 <= a -> 0 <= t ->
  Leb [set s : R | 0 < s /\ s < t /\ (a%:E < oneil_1_2_rearrangement mu f s)%E] =
    Order.min t%:E (oneil_1_2_distribution mu f a).
Proof.
move=> measure_mu measurable a0 t0.
pose value := Order.min t%:E (oneil_1_2_distribution mu f a).
pose E := [set s : R | 0 < s /\ s < t /\ (a%:E < oneil_1_2_rearrangement mu f s)%E].
have bound s := @oneil_1_2_rearranged_superlevel_bounds R X mu f measure_mu measurable a s a0.
have from : lower value `<=` E.
  move=> s [positive inside]; move: inside; rewrite /value lt_min lte_fin=> /andP[st sd].
  by split=> //; split=> //; exact: (bound s).1.
have into : E `<=` upper value.
  move=> s [positive [st inside]]; split=> //; rewrite /value le_min lee_fin (ltW st).
  exact: (bound s).2 inside.
have M := lebesgue_scalar_is_measure R.
have positive : (0 <= value)%E.
  by rewrite /value le_min lee_fin t0; exact: measure_nonnegative measure_mu _.
have finite : value \is a fin_num.
  rewrite (ge0_fin_numE positive) /value gt_min ltry //.
have identity : value = (fine value)%:E := esym (fineK finite).
have lo := @measure_mono R R Leb M _ _ from.
have hi := @measure_mono R R Leb M _ _ into.
rewrite identity (finite_initial_interval (fine_ge0 positive)) in lo.
rewrite identity (finite_initial_closed_right (fine_ge0 positive)) in hi.
change (Leb E = value).
by rewrite identity; apply/eqP; rewrite eq_le hi lo.
Qed.

Theorem oneil_1_2_rearranged_superlevel_measurable
    (X : choiceType) (mu : set X -> \bar R) (f : X -> R) (a : R) :
  is_measure mu -> (forall v, measure_measurable mu [set x | v < `|f x|]) -> 0 <= a ->
  measure_measurable Leb [set s : R | 0 < s /\ (a%:E < oneil_1_2_rearrangement mu f s)%E].
Proof.
move=> measure_mu measurable a0.
pose value := oneil_1_2_distribution mu f a.
pose E := [set s : R | 0 < s /\ (a%:E < oneil_1_2_rearrangement mu f s)%E].
have bounds s := @oneil_1_2_rearranged_superlevel_bounds R X mu f measure_mu measurable a s a0.
have from : lower value `<=` E by move=> s [positive inside]; split=> //; exact: (bounds s).1.
have into : E `<=` upper value by move=> s [positive inside]; split=> //; exact: (bounds s).2.
have M := lebesgue_scalar_is_measure R.
have interval v : measure_measurable Leb (lower v%:E).
  have equal : lower v%:E = `]0,v[%classic.
    rewrite set_itvoo; apply/seteqP; split=> x.
    - move=> [x0 xv]; apply/andP; by rewrite lte_fin in xv.
    by move=> /andP[x0 xv]; split; [|rewrite lte_fin].
  by rewrite equal; exact: lebesgue_scalar_open_interval_measurable.
have positive : (0 <= value)%E := measure_nonnegative measure_mu _.
change (measure_measurable Leb E).
case finite: value positive from into=> [v| |] positive from into.
- have null : Leb (E `\` lower v%:E) = 0%E.
    have singleton : Leb [set v] = 0%E by rewrite lebesgue_scalar_singleton.
    apply: (@measure_null_subset R R Leb M (E `\` lower v%:E) [set v] _ singleton).
    move=> x [inside not_lt].
    have [positive_x weak] := into x inside.
    have same : (x <= v)%R by move: weak; rewrite lee_fin.
    move: same; rewrite le_eqVlt=> /orP[/eqP //|strict].
    by exfalso; apply: not_lt; split=> //; rewrite lte_fin.
  have equal : E = lower v%:E `|` (E `\` lower v%:E).
    apply/seteqP; split=> x; last by move=> [Lx|[Ex _]]; [exact: from|].
    move=> Ex; by case: (pselect (lower v%:E x))=> [Lx|outside]; [left|right; split].
  rewrite equal; exact: (measure_measurable_union M (interval v) (measure_null_measurable M null)).
- have equal : E = \bigcup_i lower (((i.+1)%:R : R)%:E).
    apply/seteqP; split=> s.
    + move=> [s0 _].
      exists (Num.bound s)=> //; split; first exact s0.
      rewrite lte_fin; apply: lt_le_trans (archi_boundP (ltW s0)) _.
      by rewrite ler_nat.
    move=> [i _ [s0 _]]; apply: from; split=> //.
    by rewrite ltry.
  by rewrite equal; apply: (measure_measurable_countable_union M); [exact: countableP|move=> i _; exact: interval].
by move: positive.
Qed.

End RearrangedDistribution.
