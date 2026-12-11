(** Allard (1972), 3.1 and 4.2, pp. 429 and 434.
    The bundle over the whole open space identifies
    with the ambient bundle. This transfers integral
    varifolds and their weak convergence to the local
    representation used in the proof of 6.3. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricSubsetSeparability NormMetricScaleContinuity
  MeasureUP MeasureBasic MeasurePushforward RadonMeasureUP RadonProperPushforward
  MeasureRestriction MeasureFamilySupremum MeasureFamilySupremumUP ExtendedRealBoundsUP
  MeasureContinuityBelow StieltjesContinuityPoints BorelRegularMeasureUP NonnegativeSumSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold
  AllardRectifiableSeries AllardLocalVarifolds AllardLocalVarifoldSimilarity
  AllardCompactnessStatement AllardWeakTopology AllardWeakConvergence AllardVarifoldTangents
  AllardRadonMeasures AllardFirstVariationFunctional
  AllardFirstVariationLocality AllardLocalFirstVariation AllardLocalVarifoldOpenRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WholeSpaceVarifold.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation L := (@metric_subset R GB (pi @^-1` [set: X])).
Local Notation inc := (set_val : L -> GB).

Local Definition embed (z : GB) : L := SigSub (mem_set (Logic.I : (pi @^-1` [set: X]) z)).

Definition allard_whole_space_varifold (V : set GB -> \bar R) : set L -> \bar R :=
  measure_pushforward embed V.

Local Lemma embedK : cancel embed inc.
Proof. by []. Qed.

Local Lemma incK : cancel inc embed.
Proof. by move=> w; apply: val_inj. Qed.

Local Lemma embed_continuous : continuous embed.
Proof.
by apply: (@metric_fixed_lipschitz_continuous R GB L embed 1 ler01)=> u v; rewrite mul1r.
Qed.

Local Lemma inc_continuous : continuous inc.
Proof. exact: metric_subset_inclusion_continuous. Qed.

Local Lemma embed_preimage (A : set L) : embed @^-1` A = inc @` A.
Proof.
apply/seteqP; split=> z.
- by move=> hz; exists (embed z); last exact: embedK.
- by move=> [w hw <-]; change (A (embed (inc w))); rewrite incK.
Qed.

Lemma allard_whole_space_varifold_value (V : set GB -> \bar R) (A : set L) :
  allard_whole_space_varifold V A = V (inc @` A).
Proof. by rewrite /allard_whole_space_varifold /measure_pushforward embed_preimage. Qed.

Lemma allard_whole_space_varifold_ambient (V : set GB -> \bar R) :
  allard_local_to_ambient (allard_whole_space_varifold V) = V.
Proof.
apply: funext=> A; rewrite /allard_local_to_ambient /measure_pushforward allard_whole_space_varifold_value.
congr V; apply/seteqP; split=> z.
- by move=> [w wA <-].
- by move=> zA; exists (embed z); rewrite ?embedK.
Qed.

Theorem allard_whole_space_varifold_radon (V : set GB -> \bar R) :
  is_varifold V -> allard_local_varifold (allard_whole_space_varifold V).
Proof.
move=> is_V; split.
- exact: measure_pushforward_is_measure (varifold_measure is_V).
- apply: (@proper_continuous_radon_pushforward R GB L V (varifold_measure is_V)
    (varifold_radon is_V) embed (@metric_hausdorff R L)
    (@allard_local_bundle_locally_compact R n k setT openT) embed_continuous).
  move=> A compact_A; rewrite embed_preimage.
  exact: (continuous_compact (continuous_subspaceT inc_continuous) compact_A).
Qed.

Theorem allard_whole_space_varifold_integral (V : set GB -> \bar R) :
  is_integral_varifold V -> is_local_integral_varifold (allard_whole_space_varifold V).
Proof.
move=> [is_V [c [E [W [c_pos rect_E is_W decomp]]]]].
split; first exact: allard_whole_space_varifold_radon.
exists c, E; split=> //.
- by move=> i; exact: (rect_E i).1.
- by move=> i K compact_K _; exact: (rect_E i).2 K compact_K.
- move=> A; rewrite allard_whole_space_varifold_value decomp.
  apply: nonnegative_sum_ext=> i _.
  by rewrite (set_varifold_unique (is_W i) (set_varifold_set_varifold (rect_E i))).
Qed.

Theorem allard_whole_space_varifold_weak (V_ : nat -> set GB -> \bar R) (V : set GB -> \bar R) :
  (forall j, is_varifold (V_ j)) -> is_varifold V ->
  (V_ : nat -> allard_weak_space R GB) @ \oo --> (V : allard_weak_space R GB) ->
  (fun j => (allard_whole_space_varifold (V_ j) : allard_weak_space R L)) @ \oo -->
    (allard_whole_space_varifold V : allard_weak_space R L).
Proof.
move=> is_V_ is_V weak.
have radon_M (M : set GB -> \bar R) : is_varifold M -> is_allard_radon_measure (allard_whole_space_varifold M).
  move/allard_whole_space_varifold_radon=> [measure_M radon_M].
  exact: allard_2_6_2_federer_to_allard measure_M radon_M.
have [D [countable_D dense_D]] := @grassmann_bundle_separable R n k.
have [F [countable_F dense_F]] := @metric_subset_separable R GB (pi @^-1` [set: X])
  (@grassmann_bundle_separable R n k).
have [lower upper] := (allard_2_6_2_c countable_D dense_D (@grassmann_bundle_locally_compact R n k)
  (fun i => varifold_allard_radon (is_V_ i)) (varifold_allard_radon is_V)).1 weak.
apply: (allard_2_6_2_c countable_F dense_F (@allard_local_bundle_locally_compact R n k setT openT)
  (fun i => radon_M _ (is_V_ i)) (radon_M _ is_V)).2.
split=> A property_A.
- have open_image : open (embed @^-1` A) := (continuousP _).1 embed_continuous _ property_A.
  exact: lower _ open_image.
- have compact_image : compact (embed @^-1` A).
    rewrite embed_preimage.
    exact: (continuous_compact (continuous_subspaceT inc_continuous) property_A).
  exact: upper _ compact_image.
Qed.

Theorem allard_whole_space_variation_open (V : set GB -> \bar R) (G : set X) :
  is_varifold V -> open G ->
  allard_local_total_first_variation (allard_whole_space_varifold V) G =
    total_first_variation V G.
Proof.
move=> is_V open_G.
pose W := allard_whole_space_varifold V.
pose eta := @allard_local_total_first_variation R n k setT W.
pose nu := total_first_variation V.
have is_W := allard_whole_space_varifold_radon is_V.
have measure_eta := allard_local_total_first_variation_is_measure is_W.
have measure_nu := total_first_variation_is_measure is_V.
have cut_agree C B : compact C -> B `<=` interior C ->
    total_first_variation (@allard_local_base_cut R n k setT W C) B = nu B.
  move=> compact_C B_C.
  have is_cut := allard_local_base_cut_varifold is_W compact_C (@subsetT X C).
  apply: (@allard_first_variation_locality R n k _ _ (interior C) is_cut is_V (open_interior C) _ B B_C).
  move=> A A_C.
  have in_C : A `<=` pi @^-1` C.
    by move=> z Az; exact: (@interior_subset X C _ (A_C z Az)).
  by rewrite (allard_local_base_cut_agreement W in_C) /W allard_whole_space_varifold_ambient.
apply/le_anti/andP; split.
- change (eta G <= nu G)%E.
  apply: (extended_real_supremum_least (measure_family_supremum_specification _ _ _)).
  move=> _ [C [[compact_C _] ->]].
  rewrite /measure_restrict (cut_agree C (interior C `&` G) compact_C (fun _ hx => hx.1)).
  exact: (@measure_mono R X nu measure_nu (interior C `&` G) G (@subIsetr X (interior C) G)).
- change (nu G <= eta G)%E.
  have [K [O [compact_K open_O O_mono O_cover]]] := @open_set_compact_exhaustion R n G open_G.
  have G_E : G = \bigcup_j O j.
    apply/seteqP; split; first exact: O_cover.
    by move=> x [j _ Oj]; exact: (compact_K j).2 _ ((open_O j).2 _ Oj).
  have O_int j : O j `<=` interior (K j).
    move=> x Oj; apply: (filterS (open_O j).2).
    exact: (open_nbhs_nbhs (conj (open_O j).1 Oj)).
  have eta_E j : eta (O j) = nu (O j).
    change (allard_local_total_first_variation (allard_whole_space_varifold V) (O j) = nu (O j)).
    rewrite (allard_local_total_first_variationE is_W (compact_K j).1 (@subsetT X (K j)) (O_int j)).
    exact: (cut_agree (K j) (O j) (compact_K j).1 (O_int j)).
  have variation_increases := measure_continuity_below measure_nu
    (fun j => borel_regular_open_measurable (total_first_variation_borel_regular is_V) (open_O j).1) O_mono.
  rewrite [in leLHS]G_E.
  apply: (extended_increases_to_le_bound variation_increases)=> j.
  change (nu (O j) <= eta G)%E; rewrite -(eta_E j).
  exact: (@measure_mono R X eta measure_eta (O j) G (subset_trans (open_O j).2 (compact_K j).2)).
Qed.

End WholeSpaceVarifold.
