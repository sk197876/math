(** Allard (1972), 3.5 and 6.4, pp. 431 and 458–459.
    A finite integral varifold in an open set extends by zero
    as an ambient integral varifold. Exhaustion by relatively
    compact open subsets bounds each rectifiable carrier. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions cardinality reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure MeasureRestriction MeasurePushforward
  MeasureContinuityBelow StieltjesContinuityPoints BorelRegularMeasureUP
  HausdorffMeasure HausdorffClosedCoverAgreement RectifiableSetUP MeasureRectifiableSubset
  CountablyMeasureRectifiableOperations NonnegativeSum NonnegativeSumSupport RadonMeasureUP
  MeasureFamilySupremum ExtendedRealBoundsUP MeasureAlmostUP MeasureConullZeroIntegral MeasureIntegralUniqueness.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardRectifiableSeries AllardSetVarifold AllardLocalVarifolds
  AllardLocalVarifoldOpenRestriction AllardCompactnessStatement AllardLocalIntegralCut AllardLocalFiniteAmbient
  AllardLocalFirstVariation AllardFirstVariationFunctional AllardFirstVariationLocality AllardLocalVarifoldSimilarity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalFiniteAmbientIntegral.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation H := (@hausdorff_measure R X k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).

Theorem allard_finite_local_to_ambient_integral :
  open U -> is_local_integral_varifold V -> (V setT < +oo)%E ->
  is_integral_varifold ambient.
Proof.
move=> open_U [is_V [c [E [c0 E_U measurable_E rect_E series]]]] finite_V.
have measure_H := @hausdorff_measure_is_measure R X k.
have regular_H := @hausdorff_measure_borel_regular R X k.
have is_ambient := @allard_finite_local_to_ambient_varifold R n k U V open_U is_V finite_V.
have [K [O [compact_K open_O monotone cover]]] := @open_set_compact_exhaustion R n U open_U.
have measurable_O j := @borel_regular_open_measurable R X H regular_H (O j) (open_O j).1.
have piece j : [ /\ (forall i, is_measure_m_rectifiable H k (E i `&` O j)),
    (forall i, measure_measurable H (E i `&` O j)) &
    forall A, allard_local_base_cut V (O j) A = nonnegative_sum [set: nat]
      (fun i => (c i)%:R%:E * set_varifold (E i `&` O j) A)%E ].
  have O_int : O j `<=` interior (K j).
    move=> x Ox.
    exact: (filterS (open_O j).2 (open_nbhs_nbhs (conj (open_O j).1 Ox))).
  exact: (@allard_local_base_cut_integral_series R n k U V (O j) (K j) c E
    (compact_K j).1 (compact_K j).2 O_int (measurable_O j) E_U measurable_E rect_E series).
have rect_piece i j : is_measure_m_rectifiable H k (E i `&` O j).
  by have [rectifiable _ _] := piece j; exact: rectifiable.
have meas_piece i j : measure_measurable H (E i `&` O j).
  by have [_ measurable _] := piece j; exact: measurable.
have mass_piece i j : (H (E i `&` O j) <= V setT)%E.
  have [_ _ decomposition] := piece j.
  have locally_rectifiable : @is_locally_rectifiable_set R n k (E i `&` O j).
    split; first exact: meas_piece.
    move=> F _; apply: measure_rectifiable_subset (rect_piece i j).
    exact: subIsetl.
  pose term m := ((c m)%:R%:E * @set_varifold R n k (E m `&` O j) setT)%E.
  have single : (term i <= nonnegative_sum [set: nat] term)%E.
    have nonnegative : (0 <= term i)%E.
      apply: mule_ge0; first by rewrite lee_fin ler0n.
      exact: measure_nonnegative (varifold_measure (set_varifold_is_varifold locally_rectifiable)) _.
    rewrite -(@nonnegative_sum_singleton R nat term i nonnegative).
    exact: nonnegative_sum_subset (subsetT _).
  have total : @set_varifold R n k (E i `&` O j) setT = H (E i `&` O j).
    change (varifold_weight (@set_varifold R n k (E i `&` O j)) setT = H (E i `&` O j)).
    by rewrite (@set_varifold_weight R n k (E i `&` O j) locally_rectifiable) /measure_restrict setIT.
  apply: le_trans _ (le_trans single _).
  - rewrite /term total -[leLHS]mul1e.
    apply: lee_wpmul2r; first exact: measure_nonnegative measure_H _.
    by rewrite lee_fin ler1n; exact: c0.
  - rewrite -decomposition /allard_local_base_cut /allard_local_compact_cut
      /measure_pushforward /measure_restrict.
    exact: (@measure_mono R L V is_V.1 _ setT (subsetT _)).
have carriers i : @is_locally_rectifiable_set R n k (E i).
  have union_E : E i = \bigcup_j (E i `&` O j).
    apply/seteqP; split=> x.
    - move=> Ex; have [j _ Ox] := cover x (E_U i x Ex).
      by exists j; split.
    - by move=> [j _ [Ex _]].
  have countable_rectifiable : is_countably_measure_m_rectifiable H k (E i).
    rewrite union_E.
    exact: (@countably_measure_rectifiable_countable_union R X nat H k setT
      (fun j => E i `&` O j) measure_H (countableP setT) (fun j _ => (rect_piece i j).1)).
  have finite_E : (H (E i) < +oo)%E.
    have increasing := @measure_continuity_below R X H measure_H (fun j => E i `&` O j)
      (meas_piece i) (fun j l jl x hx => conj hx.1 (monotone j l jl x hx.2)).
    rewrite -union_E in increasing.
    exact: le_lt_trans (extended_increases_to_le_bound increasing (mass_piece i)) finite_V.
  split; first exact: measurable_E.
  move=> F _.
  exact: (@measure_rectifiable_subset R X H k (E i) (E i `&` F)
    (@subIsetl X (E i) F) (conj countable_rectifiable finite_E)).
split; first exact: is_ambient.
exists c, E, (fun i => @set_varifold R n k (E i)); split=> //.
- by move=> i; exact: set_varifold_set_varifold (carriers i).
- move=> B; rewrite /ambient /allard_local_to_ambient /measure_pushforward series.
  congr (nonnegative_sum _ _); apply: funext=> i; congr (_ * _)%E.
  rewrite /set_varifold; congr (H _).
  apply/seteqP; split=> x [Ex [S [tangent bundle]]]; split=> //; exists S; split=> //.
  + by have [z Bz <-] := bundle.
  + have member : (pi @^-1` U) (x,S) := E_U i x Ex.
    by exists (SigSub (mem_set member)).
Qed.

Theorem allard_finite_local_to_ambient_stationary :
  open U -> allard_local_varifold V -> (V setT < +oo)%E ->
  @allard_local_total_first_variation R n k U V U = 0%E ->
  is_stationary_in ambient U.
Proof.
move=> open_U is_V finite_V stationary.
have is_ambient := @allard_finite_local_to_ambient_varifold R n k U V open_U is_V finite_V.
have [K [O [compact_K open_O monotone cover]]] := @open_set_compact_exhaustion R n U open_U.
pose nu := @total_first_variation R n k ambient.
pose eta := @allard_local_total_first_variation R n k U V.
have measure_nu := total_first_variation_is_measure is_ambient.
have regular_nu := total_first_variation_borel_regular is_ambient.
have measure_eta := allard_local_total_first_variation_is_measure is_V.
have inside_U j : O j `<=` U := subset_trans (open_O j).2 (compact_K j).2.
have vanish j : nu (O j) = 0%E.
  have O_int : O j `<=` interior (K j).
    move=> x Ox; exact: (filterS (open_O j).2 (open_nbhs_nbhs (conj (open_O j).1 Ox))).
  pose cut := allard_local_base_cut V (K j).
  have is_cut := allard_local_base_cut_varifold is_V (compact_K j).1 (compact_K j).2.
  have same B : B `<=` pi @^-1` (O j) -> cut B = ambient B.
    move=> inside.
    exact: (@allard_local_base_cut_agreement R n k U V (K j) B
      (fun z Bz => (open_O j).2 (pi z) (inside z Bz))).
  have compare : total_first_variation cut (O j) = nu (O j).
    exact: (@allard_first_variation_locality R n k cut ambient (O j)
      is_cut is_ambient (open_O j).1 same (O j) (@subset_refl X (O j))).
  have local := @allard_local_total_first_variationE R n k U V is_V (K j) (O j)
    (compact_K j).1 (compact_K j).2 O_int.
  have local_eq : nu (O j) = eta (O j) := etrans (esym compare) (esym local).
  rewrite local_eq.
  apply/eqP; rewrite eq_le (measure_nonnegative measure_eta _) andbT.
  have bound : (eta (O j) <= eta U)%E := @measure_mono R X eta measure_eta (O j) U (inside_U j).
  by move: bound; rewrite /eta stationary.
have union_U : U = \bigcup_j O j.
  apply/seteqP; split; first exact: cover.
  by move=> x [j _ Ox]; exact: inside_U j x Ox.
have limit := @measure_continuity_below R X nu measure_nu O
  (fun j => borel_regular_open_measurable regular_nu (open_O j).1) monotone.
change (nu U = 0%E).
apply/eqP; rewrite eq_le (measure_nonnegative measure_nu _) andbT union_U.
have bound j : (nu (O j) <= 0)%E by rewrite vanish.
exact: (extended_increases_to_le_bound limit bound).
Qed.

Lemma allard_zero_local_integral_varifold :
  open U -> is_local_integral_varifold (fun _ : set L => 0%E) /\
  @allard_local_total_first_variation R n k U (fun _ : set L => 0%E) U = 0%E.
Proof.
move=> open_U.
pose zero := (fun _ : set L => (0 : \bar R)).
have measure_zero : is_measure zero.
  constructor; first by move=> A; exact: lexx.
  by move=> A F _ _; exact: nonnegative_sum_nonnegative.
have radon_zero : is_radon_measure zero.
  constructor.
  - exact: (@metric_hausdorff R L).
  - exact: (@allard_local_bundle_locally_compact R n k U open_U).
  - move=> C _; exact: (ltry (0:R)).
  - by move=> O _ A; rewrite /= adde0.
  - move=> O _ b lower; exact: lower set0 compact0 (sub0set O).
  - move=> A b upper; exact: upper setT openT (subsetT A).
have local_zero : allard_local_varifold zero by split.
split.
- split; first exact: local_zero.
  exists (fun _ => 1%N), (fun _ => set0); split.
  + by move=> j.
  + by move=> j; exact: sub0set.
  + by move=> j; exact: (@measure_measurable_empty R X H (@hausdorff_measure_is_measure R X k)).
  + move=> j C _ _; rewrite set0I.
    have measure_H := @hausdorff_measure_is_measure R X k.
    have null := measure_empty measure_H.
    split; first exact: countably_measure_rectifiable_null measure_H null.
    by rewrite null.
  + move=> A.
    symmetry; apply: nonnegative_sum_zero=> j _.
    by rewrite empty_set_varifold mule0.
- pose eta := @allard_local_total_first_variation R n k U zero.
  have measure_eta := allard_local_total_first_variation_is_measure local_zero.
  change (eta U = 0%E).
  apply/eqP; rewrite eq_le (measure_nonnegative measure_eta _) andbT.
  apply: (extended_real_supremum_least (measure_family_supremum_specification _ _ _)).
  move=> _ [C [[compact_C C_U] ->]]; rewrite /measure_restrict.
  pose cut := allard_local_base_cut zero C.
  have is_cut := allard_local_base_cut_varifold local_zero compact_C C_U.
  apply: le_trans (total_first_variation_mono cut (@subIsetl X (interior C) U)) _.
  rewrite (total_first_variation_open cut (open_interior C)).
  apply: ge_ereal_sup=> _ [g [Dg [admissible ->]]].
  have [is_test _ _] := admissible.
  have integral := @first_variation_integral R n k cut g Dg is_cut is_test.
  have null_integral := @measure_almost_zero_integral R GB cut (varifold_measure is_cut) _ (erefl 0%E).
  by rewrite (measure_integral_unique integral (null_integral _)).
Qed.

End LocalFiniteAmbientIntegral.
