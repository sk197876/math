(** O'Neil (1963), Lemma 1.5. Measurability and countable
    finite-mass covers for the densities in the layer argument. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals constructive_ereal ereal topology.
From Federer Require Import ExtendedRealOrderTopology CountableOrderIntervals MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureSplit MeasureAlmostUP MeasureAlmostBasic RegularMeasureUP LebesgueScalarMeasure
  MeasureDensityUP MeasureDensity NonnegativeDensitySetUpperBound CountablyMeasurableUP
  CountablyMeasurableBasic CountablyMeasurableSequences CountablyMeasurableUnions
  MeasurableFunctionUP MeasurableExtendedRationalRays PartialFunctionUP PartialFunctionBasic
  PartialExtendedOrderLoci.
From ONeil1963 Require Import DistributionRearrangement RearrangedDistribution RearrangedPositiveDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedPositiveDensityLaws.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation LM := (lebesgue_scalar_is_measure R).
Local Notation h := (@oneil_1_5_positive_rearranged_density R X mu f).
Local Notation D := (partial_function_total (fun x : R => (h x : extended_real_line R))).

Theorem oneil_1_5_positive_rearranged_density_measurable :
  is_measure mu -> (forall a, measure_measurable mu [set x | a < `|f x|]) ->
  is_measure_measurable_function Leb D.
Proof.
move=> measure_mu levels.
have dom : measure_almost_everywhere Leb (partial_function_domain D).
  by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true LM.
apply: (@measurable_extended_rational_upper_rays_iff R R Leb LM D dom).2=> q.
pose a := (ratr q:R).
have preimage : partial_function_preimage D [set y : extended_real_line R | (a%:E < y)%E] =
    [set x | (a%:E < h x)%E].
  by apply/seteqP; split=> x; [move=> [z [<- above]]|move=> above; exists (h x)].
change (measure_measurable Leb (partial_function_preimage D [set y : extended_real_line R | (a%:E < y)%E])).
rewrite preimage.
case: (leP 0 a)=> a0.
- have equal : [set x | (a%:E < h x)%E] =
      [set x | 0 < x /\ (a%:E < oneil_1_2_rearrangement mu f x)%E].
    apply/seteqP; split=> x.
    + rewrite /mkset /oneil_1_5_positive_rearranged_density; case: ifP=> xp; first by split.
      by rewrite lte_fin ltNge a0.
    by move=> [xp above]; rewrite /mkset /oneil_1_5_positive_rearranged_density xp.
  rewrite equal.
  exact: (@oneil_1_2_rearranged_superlevel_measurable R X mu f a measure_mu levels a0).
have equal : [set x | (a%:E < h x)%E] = setT.
  apply/seteqP; split=> x // _.
  have zero_le : (0 <= h x)%E.
    by rewrite /oneil_1_5_positive_rearranged_density; case: ifP=> _; [exact: oneil_1_2_rearrangement_nonnegative|exact: lexx].
  apply: lt_le_trans _ zero_le; by rewrite lte_fin.
by rewrite equal; exact: measure_measurable_whole LM.
Qed.

End RearrangedPositiveDensityLaws.

Section FiniteDensityCover.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (h : X -> extended_real_line R).
Local Notation D := (partial_function_total h).
Local Notation nu := (measure_with_density mu D).

Theorem oneil_1_5_countably_measurable_finite_density :
  is_measure mu -> is_regular_measure mu -> measure_countably_measurable mu setT ->
  is_measure_measurable_function mu D -> (forall x, (0 <= h x)%E) -> (forall x, h x \is a fin_num) ->
  measure_countably_measurable nu setT.
Proof.
move=> measure_mu regular_mu count_mu measured nonnegative finite.
have nonnegative_D : measure_almost_everywhere mu (partial_extended_nonnegative_locus D).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu))=> x _.
  by exists (h x); split; last exact: nonnegative.
have measure_nu := @measure_with_density_is_measure R X mu measure_mu D nonnegative_D.
have [C [whole cover]] := (countably_measurable_sequence_iff measure_mu setT).1 count_mu.
pose cut (i : nat * nat) := C i.1 `&` [set x | (h x <= (i.2.+1%:R:R)%:E)%E].
have all_cut : (setT : set X)=\bigcup_(i : nat * nat) cut i.
  apply/seteqP; split=> x // _.
  have [j _ inside] : (\bigcup_n C n) x by rewrite -whole.
  exists (j,Num.bound (fine (h x)))=> //; split; first exact inside.
  rewrite /mkset /= -(fineK (finite x)) lee_fin.
  have x0 := fine_ge0 (nonnegative x).
  by apply: le_trans (ltW (archi_boundP x0)) _; rewrite ler_nat leqnSn.
rewrite all_cut; apply: countably_measurable_countable_union (countableP _) _=> i.
apply: finite_measurable_set_countably_measurable.
- apply: (@measure_with_density_measurable R X mu measure_mu D (cut i) nonnegative_D).
  have measured_half : measure_measurable mu [set x | (h x <= (i.2.+1%:R:R)%:E)%E].
    have ray := @order_strict_upper_ray_open _ [the orderTopologicalType _ of order_topology (\bar R)]
      ((i.2.+1%:R:R)%:E).
    have mray := measurable_function_open_preimage measured ray.
    have equal : [set x | (h x <= (i.2.+1%:R:R)%:E)%E] =
        ~` (partial_function_preimage D [set y : extended_real_line R | ((i.2.+1%:R:R)%:E < y)%E]).
      apply/seteqP; split=> x.
      + move=> le_x [y [<- greater]]; by move: le_x; rewrite /mkset leNgt greater.
      move=> outside; rewrite /mkset leNgt; apply/negP=> above.
      by apply: outside; exists (h x); split.
    by rewrite equal; exact: measure_measurable_complement mray.
  exact: (@measure_measurable_intersection R X mu measure_mu (C i.1) _ (cover i.1).1 measured_half).
have c0 : (0:R) < i.2.+1%:R by rewrite ltr0n.
have bound := @nonnegative_density_set_upper_bound R X mu nu measure_mu h (cut i) i.2.+1%:R
  regular_mu (measure_with_density_laws mu D) c0 (fun x inside => inside.2).
have finite_C : mu (C i.1) \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)); exact: (cover i.1).2.
have cut_le := @measure_mono R X mu measure_mu (cut i) (C i.1) (fun x inside => inside.1).
have c_E0 : (0 <= (i.2.+1%:R:R)%:E)%E by rewrite lee_fin ltW.
apply: le_lt_trans bound _.
apply: le_lt_trans (lee_wpmul2l c_E0 cut_le) _.
by rewrite -(fineK finite_C) -EFinM ltry.
Qed.

End FiniteDensityCover.
