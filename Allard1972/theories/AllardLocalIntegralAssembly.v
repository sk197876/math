(** Allard (1972), end of the proof of 6.4, p. 459, on an open
    domain. Integral representations on relatively compact
    neighbourhoods assemble by disjointifying the open cover
    and restricting each carrier to the resulting Borel set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions cardinality reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureCountableAdditivity SetSequenceDisjointification
  NonnegativeSum NonnegativeSumSupport
  TopologicalBorel BorelFamilyBasic BorelRegularMeasureUP ContinuousBorelPreimages RadonBorelRegularity
  HausdorffMeasure HausdorffClosedCoverAgreement RectifiableSetUP MeasureRectifiableSubset.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds
  AllardRectifiableSeries AllardRectifiableSum AllardRectifiabilityCriterion
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalIntegralCut AllardWholeSpaceVarifold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalIntegralAssembly.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation H := (@hausdorff_measure R X k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation inc W := (set_val : L W -> GB).
Variable V : set (L U) -> \bar R.
Variables (K O : nat -> set X).
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation cut C := (@allard_local_base_cut R n k U V C).

Theorem allard_6_4_local_integral_from_cuts :
  allard_local_varifold V -> (forall j, compact (K j) /\ K j `<=` U) ->
  (forall j, open (O j) /\ O j `<=` K j) -> U `<=` \bigcup_j O j ->
  (forall j, is_integral_varifold (cut (K j))) -> is_local_integral_varifold V.
Proof.
move=> is_V compact_K open_O cover_O integral_cuts.
have measure_V := is_V.1.
have measure_H := @hausdorff_measure_is_measure R X k.
pose P := set_sequence_disjointify O.
have P_O j : P j `<=` O j by move=> x [inside _].
have borel_P j : borel_set (P j).
  have open_prefix : open (set_sequence_prefix O j).
    by apply: bigcup_open=> i _; exact: (open_O i).1.
  apply: (borel_family_binary_intersection (borel_sets_family X)).
  - exact: open_borel_set (open_O j).1.
  - exact: borel_set_complement (open_borel_set open_prefix).
have P_K j := subset_trans (P_O j) (open_O j).2.
have P_U j := subset_trans (P_K j) (compact_K j).2.
have pieces j : exists (m : nat -> nat) (E : nat -> set X),
    [ /\ (forall i, (0 < m i)%N), (forall i, E i `<=` U),
      (forall i, @is_locally_rectifiable_set R n k (E i)) &
      forall A : set GB, cut (P j) A = nonnegative_sum [set: nat]
        (fun i => ((m i)%:R%:E * @set_varifold R n k (E i) A)%E) ].
  have [is_W [m [E [W [m0 rect_E is_Wi series]]]]] := integral_cuts j.
  have [q inside] := allard_compact_origin_ball (compact_K j).1.
  pose D := metric_closed_ball (0:X) q.+1%:R.
  have compact_D := @euclidean_closed_metric_ball_compact R n 0 q.+1%:R.
  have K_int : K j `<=` interior D.
    move=> x Kx.
    have x_open : metric_open_ball (0:X) q.+1%:R x.
      exact: le_lt_trans (inside x Kx) (ltac:(by rewrite ltr_nat) : (q%:R : R) < q.+1%:R).
    apply: (filterS _ (open_nbhs_nbhs (conj (metric_open_ball_open (0:X) q.+1%:R) x_open)))=> y nearby.
    exact: ltW nearby.
  have H_P := @borel_regular_borel_measurable R X H measure_H (@hausdorff_measure_borel_regular R X k) _ (borel_P j).
  pose W' := @allard_whole_space_varifold R n k (cut (K j)).
  have W'_series A : W' A = nonnegative_sum [set: nat]
      (fun i => ((m i)%:R%:E * @set_varifold R n k (E i) (inc setT @` A))%E).
    rewrite /W' allard_whole_space_varifold_value series.
    by apply: nonnegative_sum_ext=> i _; rewrite (rectifiable_varifold_components rect_E is_Wi i).
  have [rect_EP meas_EP formula] := @allard_local_base_cut_integral_series R n k setT W' (P j) D m E
    compact_D (@subsetT X D) (subset_trans (P_K j) K_int) H_P
    (fun i => @subsetT X (E i)) (fun i => (rect_E i).1) (fun i A hA _ => (rect_E i).2 A hA) W'_series.
  exists m, (fun i => E i `&` P j); split=> //.
  - by move=> i x [_ Px]; exact: P_U j x Px.
  - move=> i; split; first exact: meas_EP.
    move=> A _; apply: measure_rectifiable_subset (rect_EP i).
    by move=> x [].
  - move=> A; rewrite -formula.
    change (ambient (pi @^-1` (P j) `&` A) = allard_local_to_ambient W' (pi @^-1` (P j) `&` A)).
    rewrite /W' allard_whole_space_varifold_ambient.
    have inside_j : pi @^-1` (P j) `&` A `<=` pi @^-1` (K j) by move=> z [Pz _]; exact: P_K j _ Pz.
    by rewrite (allard_local_base_cut_agreement V inside_j).
have [m pieces_m] := choice pieces.
have [E properties] := choice pieces_m.
have m0 j i : (0 < m j i)%N by case: (properties j)=> positive _ _ _; exact: positive.
have E_U j i : E j i `<=` U by case: (properties j)=> _ inside _ _; exact: inside.
have rect_E j i : is_locally_rectifiable_set k (E j i).
  by case: (properties j)=> _ _ rectifiable _; exact: rectifiable.
have equation j A : cut (P j) A = nonnegative_sum [set: nat]
    (fun i => (m j i)%:R%:E * @set_varifold R n k (E j i) A)%E.
  by case: (properties j)=> _ _ _ formula; exact: formula.
have local_formula (A : set (L U)) : V A = nonnegative_sum [set: nat]
    (fun j => cut (P j) (inc U @` A)).
  pose Q j := (inc U) @^-1` (pi @^-1` P j).
  have measurable_Q j : measure_measurable V (Q j).
    apply: (@borel_regular_borel_measurable R (L U) V measure_V (radon_borel_regular measure_V is_V.2)).
    exact: (continuous_borel_preimage (@metric_subset_inclusion_continuous R GB (pi @^-1` U))
      (continuous_borel_preimage (@grassmann_bundle_point_continuous R n k) (borel_P j))).
  have cover : (\bigcup_j Q j) = setT.
    rewrite /Q -!preimage_bigcup set_sequence_disjointify_union.
    apply/seteqP; split=> // z _.
    exact: cover_O _ (set_valP z).
  have disjoint j l : j != l -> forall z, Q j z -> Q l z -> False.
    move=> ne z; exact: (@set_sequence_disjointify_disjoint X O j l ne (pi (inc U z))).
  have mass := @measure_sequence_disjoint_additivity R (L U) (measure_restrict V A)
    (measure_restrict_is_measure measure_V A) Q
    (fun j => @measure_restrict_measurable R (L U) V A (Q j) (measurable_Q j)) disjoint.
  rewrite cover /measure_restrict setIT in mass.
  rewrite mass; apply: nonnegative_sum_ext=> j _.
  change (V (A `&` Q j) = V ((inc U) @^-1` (pi @^-1` (P j) `&` inc U @` A))).
  congr V; apply/seteqP; split=> z.
  - by move=> [Az Pz]; split=> //; exists z.
  - move=> [Pz [w Aw wz]]; have e : w = z by apply: val_inj.
    by subst w; split.
have ambient_series A : ambient A = nonnegative_sum [set: nat] (fun j => (1:R)%:E *
    nonnegative_sum [set: nat] (fun i => (m j i)%:R%:E * @set_varifold R n k (E j i) A))%E.
  rewrite /allard_local_to_ambient /measure_pushforward local_formula.
  apply: nonnegative_sum_ext=> j _; rewrite mul1e -equation.
  change (V ((inc U) @^-1` (pi @^-1` (P j) `&` inc U @` ((inc U) @^-1` A))) =
    V ((inc U) @^-1` (pi @^-1` (P j) `&` A))).
  congr V; apply/seteqP; split=> z.
  - by move=> [Pz [w Aw eq]]; split=> //; rewrite -eq.
  - by move=> [Pz Az]; split=> //; exists z.
pose d l := if @pickle_inv (nat * nat)%type l is Some (j,i) then m j i else 1%N.
pose E' := @rectifiable_series_set R n E.
have expansion := @rectifiable_series_varifold_expansion R n k (fun _ => 1)
  (fun j i => (m j i)%:R) E (fun _ => ltr01) (fun j i => ltac:(by rewrite ltr0n m0)) rect_E ambient ambient_series.
split=> //; exists d, E'; split.
- by move=> l; rewrite /d; case: (@pickle_inv (nat * nat)%type l)=> [[j i]|]; rewrite ?m0.
- by move=> l; rewrite /E' /rectifiable_series_set; case: (@pickle_inv (nat * nat)%type l)=> [[j i]|]; [exact: E_U | exact: sub0set].
- by move=> l; exact: (@rectifiable_series_set_rectifiable R n k E rect_E l).1.
- by move=> l C hC _; exact: (@rectifiable_series_set_rectifiable R n k E rect_E l).2 C hC.
- move=> A.
  have original : ambient (inc U @` A) = V A.
    rewrite /allard_local_to_ambient /measure_pushforward; congr V.
    apply/seteqP; split=> z.
    + by move=> [w Aw same]; have -> : z = w by apply: val_inj.
    + by move=> Az; exists z.
  rewrite -original expansion; apply: nonnegative_sum_ext=> l _.
  by rewrite /d /rectifiable_series_coefficient; case: (@pickle_inv (nat * nat)%type l)=> [[j i]|]; rewrite ?mul1r.
Qed.

End LocalIntegralAssembly.
