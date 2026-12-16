(** Calderón–Zygmund (1952), Chapter I, Lemma 1, pp. 91–92.
    The local decomposition and volume estimate for p = 1. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureCountableAdditivity MeasureDensity
  PartialExtendedOrderLoci PartialFunctionUP MeasureIntegralUP
  MeasureIntegralUniqueness MeasureSubsetIntegral RealSubsetIntegralGraph
  SummableDensityMass SummableRealFunctionUP NonnegativeSum NonnegativeSumScale
  GeometricPowerBounds.
From Giusti2003 Require Import CalderonZygmundCubes CalderonZygmundCubeVolume
  CalderonZygmundCellMeans CalderonZygmundDecomposition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CubeDecomposition.
Variables (R : realType) (m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (euclidean_lebesgue_is_measure R m).
Local Notation I := {ffun 'I_m -> nat}.
Local Notation J := (nat * I)%type.
Variable f : X -> R.
Local Notation F := (real_total_integrand f).
Local Notation nu := (measure_with_density Leb F).

Hypotheses (summable_f : is_measure_summable Leb F) (nonnegative_f : forall x, 0 <= f x).

(** Source for [cz_density_nonnegative]: blueprint lem:cz1,
    the nonnegative density measure of the summable input. *)
Local Lemma cz_density_nonnegative :
  measure_almost_everywhere Leb (partial_extended_nonnegative_locus F).
Proof.
apply: (measure_almost_everywhere_mono measure_Leb _ (measure_almost_everywhere_true measure_Leb)).
move=> x _; exists (f x)%:E; split.
  exact/real_total_integrand_graph.
by rewrite lee_fin.
Qed.

(** Source for [cz_1_cube_decomposition]: Calderón–Zygmund (1952),
    Chapter I, Lemma 1 for p = 1, on one starting cube.
    The mass estimate is the local form of blueprint lem:cz1(3). *)
Theorem cz_1_cube_decomposition (a : R_n R m) (s t : R) :
  0 < s -> 0 < t ->
  let Q := giusti_calderon_zygmund_domain a s in
  let C (i : J) := giusti_calderon_zygmund_cube a s i.1 i.2 in
  giusti_calderon_zygmund_mean Leb f Q <= t ->
  exists G : set J,
    let A := \bigcup_(i in G) C i in
    [ /\ countable G,
      (forall i, G i -> measure_measurable Leb (C i) /\ C i `<=` Q /\
        (t%:E * Leb (C i) < nu (C i) <= ((2:R)^+m * t)%:E * Leb (C i))%E),
      (forall i j x, G i -> G j -> C i x -> C j x -> i = j),
      measure_almost_everywhere_on Leb (Q `\` A) [set x | f x <= t] &
      (t%:E * Leb A <= nu A)%E ].
Proof.
move=> s0 t0 Q C mean_Q.
have [G [countable_G [properties [disjoint_G valid_off]]]] :=
  @giusti_2_10_calderon_zygmund R m a s s0 f summable_f nonnegative_f t mean_Q.
pose A := \bigcup_(i in G) C i.
have ae_nonnegative := cz_density_nonnegative.
have measure_nu := measure_with_density_is_measure measure_Leb ae_nonnegative.
have measurable_G i : G i -> measure_measurable Leb (C i) := fun hi => (properties i hi).1.
have measurable_nu i : G i -> measure_measurable nu (C i).
  move=> hi.
  exact: (@measure_with_density_measurable R X Leb measure_Leb F (C i)
    ae_nonnegative (measurable_G i hi)).
have value i : G i -> nu (C i) = (giusti_calderon_zygmund_integral Leb f (C i))%:E.
  move=> hi.
  have mC := measurable_G i hi.
  apply: (measure_integral_unique (summable_density_measurable_mass
    measure_Leb summable_f mC)).
  exact (@giusti_2_10_integral_on_cell R X Leb measure_Leb f summable_f (C i) mC).
have real_bounds i : G i ->
    (t%:E * Leb (C i) < nu (C i) <= ((2:R)^+m * t)%:E * Leb (C i))%E.
  move=> hi.
  have [_ [_ /andP [lower upper]]] := properties i hi.
  have valid : forall j : 'I_m, (i.2 j < 2^i.1)%N.
    apply: contrapT=> invalid.
    have empty_C : giusti_calderon_zygmund_cube a s i.1 i.2 = set0 :=
      @giusti_2_10_invalid_cell_empty R m a s i.1 i.2 invalid.
    by move: lower; rewrite /giusti_calderon_zygmund_mean empty_C
      (measure_empty measure_Leb) /= invr0 mulr0 ltNge (ltW t0).
  have volume := (@giusti_2_10_cell_volume R m a s s0 i.1 i.2 valid).2.
  have volume0 := exprn_gt0 m (@giusti_calderon_zygmund_side_positive R s s0 i.1).
  rewrite /giusti_calderon_zygmund_mean volume /= in lower upper.
  move: lower upper; rewrite ltr_pdivlMr // ler_pdivrMr // => lower upper.
  by rewrite (value i hi) /C volume -!EFinM lte_fin lee_fin lower upper.
exists G; split=> //.
- move=> i hi; have [measurable [inside _]] := properties i hi.
  by split=> //; split; last exact: real_bounds.
- apply: (measure_null_subset measure_Leb _ valid_off).
  move=> x [[in_Q outside_A] large] ok; exact: large (ok in_Q outside_A).
have disjoint i j : G i -> G j -> i != j -> forall x, C i x -> C j x -> False.
  move=> hi hj /negP near x xi xj; apply: near; apply/eqP.
  exact: disjoint_G i j x hi hj xi xj.
rewrite (measure_countable_disjoint_additivity measure_Leb countable_G measurable_G disjoint).
rewrite (measure_countable_disjoint_additivity measure_nu countable_G measurable_nu disjoint).
rewrite -nonnegative_sum_scale ?(measure_nonnegative measure_Leb) ?lee_fin ?(ltW t0) //.
apply: nonnegative_sum_mono=> i hi.
exact: ltW (andP (real_bounds i hi)).1.
by move=> i _; exact: measure_nonnegative measure_Leb _.
Qed.
(** Source for [cz_1_cube_decomposition_compact_support]: the compactly
    supported instance of blueprint lem:cz1 used in thm:weak.
    A single sufficiently large starting cube contains the support. *)
Theorem cz_1_cube_decomposition_compact_support (a : R_n R m) (r t : R) :
  (0 < m)%N -> 0 < t ->
  (forall x, ~ giusti_calderon_zygmund_domain a r x -> f x = 0) ->
  exists (k : nat) (G : set J),
    let C (i : J) := giusti_calderon_zygmund_cube a ((2:R)^+k) i.1 i.2 in
    let A := \bigcup_(i in G) C i in
    [ /\ countable G,
      (forall i, G i -> measure_measurable Leb (C i) /\
        (t%:E * Leb (C i) < nu (C i) <= ((2:R)^+m * t)%:E * Leb (C i))%E),
      (forall i j x, G i -> G j -> C i x -> C j x -> i = j),
      measure_almost_everywhere_on Leb (~` A) [set x | f x <= t] &
      (t%:E * Leb A <= nu A <= nu setT)%E ].
Proof.
move=> m0 t0 supported.
have measurable_T : measure_measurable Leb setT.
  by move=> B; rewrite setIT setDT (measure_empty measure_Leb) adde0.
pose b := giusti_calderon_zygmund_integral Leb f setT.
have two1 : (1 : R) < 2 by rewrite ltr1n.
have [k large] := @geometric_powers_unbounded R 2 (Num.max r (b / t)) two1.
pose s := (2 : R)^+k.
have s1 : 1 <= s by rewrite /s exprn_ege1 // ler1n.
have s0 : 0 < s := lt_le_trans ltr01 s1.
have r_le : r <= Num.max r (b / t) by rewrite le_max lexx.
have b_le : b / t <= Num.max r (b / t) by rewrite le_max lexx orbT.
have rs := le_lt_trans r_le large.
have mass_side := le_lt_trans b_le large.
have side_mass : b <= t * s^+m.
  have s_power := @ler_weXn2l R s s1 1 m m0.
  rewrite expr1 in s_power.
  have bs : b < s * t by move: mass_side; rewrite ltr_pdivrMr.
  rewrite mulrC in bs.
  have scaled : t * s <= t * s^+m by rewrite (ler_pM2l t0).
  exact: ltW (lt_le_trans bs scaled).
pose Q := giusti_calderon_zygmund_domain a s.
pose j : I := [ffun _ => 0%N].
have root_j : forall i, (j i < 1)%N by move=> i; rewrite /j ffunE.
have root : giusti_calderon_zygmund_cube a s 0 j = Q :=
  @giusti_2_10_valid_root R m a s s0 j root_j.
have [meas_Q volume_Q] := @giusti_2_10_cell_volume R m a s s0 0 j root_j.
rewrite root in meas_Q.
rewrite root /giusti_calderon_zygmund_side expn0 divr1 in volume_Q.
have mean_Q : giusti_calderon_zygmund_mean Leb f Q <= t.
  rewrite /giusti_calderon_zygmund_mean volume_Q /= ler_pdivrMr ?exprn_gt0 //.
  apply: le_trans _ side_mass.
  exact (@giusti_2_10_integral_mono R X Leb measure_Leb f summable_f nonnegative_f
    Q setT meas_Q measurable_T (subsetT _)).
have [G [count_G bounds disjoint ae_off union_bound]] := cz_1_cube_decomposition s0 t0 mean_Q.
exists k, G; split=> //.
- move=> i hi; have [measurable [_ mass]] := bounds i hi.
  by split.
- apply: (measure_null_subset measure_Leb _ ae_off).
  move=> x [outside_A large_f]; split; last exact: large_f.
  split=> //; case: (pselect (Q x))=> // outside_Q.
  exfalso; apply: large_f.
  have outside_r : ~ giusti_calderon_zygmund_domain a r x.
    move=> in_r; apply: outside_Q=> i.
    have /andP [left right] := in_r i.
    apply/andP; split=> //.
    by apply: lt_trans right _; rewrite ltrD2l.
  change (is_true (f x <= t)).
  by rewrite (supported x outside_r); exact: ltW t0.
apply/andP; split=> //.
have measure_nu := measure_with_density_is_measure measure_Leb cz_density_nonnegative.
exact: (@measure_mono R X nu measure_nu _ _ (subsetT _)).
Qed.
End CubeDecomposition.
