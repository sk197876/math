(** Allard (1972), proof of 6.3, p. 458. Cut to the
    compact ball whose boundary has zero limiting weight
    and discard the complement of the good centres.
    Open-set and compact-set bounds give the weak limit
    of the restricted varifolds. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricSubsetSeparability SubtypeCompactHausdorff IsotropyGroupTopology
  MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasurePushforward
  RadonMeasureUP RadonBorelRegularity TopologicalBorel ContinuousBorelPreimages
  BorelRegularRestriction ExtendedRealSumUpperBounds.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalVarifoldSimilarity AllardLocalWeightRegularity AllardMeasures
  AllardRadonMeasures AllardWeakTopology AllardWeakConvergence AllardExtendedLimits
  AllardCompactnessStatement AllardVarifoldTangents.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessRestrictedLimit.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (U K : set X).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pre A := (inc @^-1` A).
Local Notation cut V := (@allard_local_base_cut R n k U V K).
Local Notation weight V := (@local_varifold_weight R n k U V).
Local Notation keep V A := (measure_restrict (cut V) (pi @^-1` A)).

Lemma allard_6_3_cut_restrict (V : set L -> \bar R) (A : set X) : A `<=` K ->
  keep V A = allard_local_base_cut V A.
Proof.
move=> A_K; apply: funext=> B.
rewrite /allard_local_base_cut /allard_local_compact_cut /measure_pushforward /measure_restrict.
congr (V _); apply/seteqP; split=> z.
- by move=> [_ h].
- by move=> [Az Bz]; split=> //; exact: A_K.
Qed.

Variables (V_ : nat -> set L -> \bar R) (V : set L -> \bar R) (A : nat -> set X).

Theorem allard_6_3_good_restrictions_weak :
  open U -> compact K -> K `<=` U ->
  (forall i, allard_local_varifold (V_ i)) -> allard_local_varifold V ->
  (V_ : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L) ->
  (forall i, borel_set (A i) /\ A i `<=` K) -> weight V (K `\` interior K) = 0%E ->
  limn_esup (fun i => weight (V_ i) (K `\` A i)) = 0%E ->
  [/\ (forall i, is_varifold (keep (V_ i) (A i))) &
    ((fun i => keep (V_ i) (A i)) : nat -> allard_weak_space R GB) @ \oo -->
      (cut V : allard_weak_space R GB)].
Proof.
move=> open_U compact_K K_U is_V_ is_V weak good boundary lost.
have [D [count_D dense_D]] := @grassmann_bundle_separable R n k.
have locally_compact := @grassmann_bundle_locally_compact R n k.
have [F [count_F dense_F]] := @metric_subset_separable R GB (pi @^-1` U)
  (@grassmann_bundle_separable R n k).
have local_compact := @allard_local_bundle_locally_compact R n k U open_U.
have radon_local (W : set L -> \bar R) : allard_local_varifold W -> is_allard_radon_measure W.
  by move=> [measure_W radon_W]; exact: allard_2_6_2_federer_to_allard measure_W radon_W.
have [lower upper] := (allard_2_6_2_c count_F dense_F local_compact
  (fun i => radon_local (V_ i) (is_V_ i)) (radon_local V is_V)).1 weak.
have [measure_cut radon_cut] := allard_local_base_cut_varifold is_V compact_K K_U.
have is_keep i : is_varifold (keep (V_ i) (A i)).
  have [measure_i radon_i] := allard_local_base_cut_varifold (is_V_ i) compact_K K_U.
  have measure_keep := measure_restrict_is_measure measure_i (pi @^-1` A i).
  have borel_pre : borel_set (pi @^-1` A i).
    exact: (@continuous_borel_preimage GB X pi (@grassmann_bundle_point_continuous R n k) (A i) (good i).1).
  have regular_keep := @borel_regular_restrict_borel R GB (cut (V_ i)) measure_i
    (radon_borel_regular measure_i radon_i) (pi @^-1` A i) borel_pre.
  have radon_keep : is_allard_radon_measure (keep (V_ i) (A i)).
    constructor; first exact: allard_2_6_1_backward measure_keep regular_keep.
    move=> C compact_C; apply: le_lt_trans _ (radon_compact_finite radon_i compact_C).
    exact: (@measure_mono R GB (cut (V_ i)) measure_i (pi @^-1` A i `&` C) C
      (@subIsetr GB (pi @^-1` A i) C)).
  have [_ radon] := @allard_2_6_2_allard_to_federer R GB D (keep (V_ i) (A i))
    count_D dense_D locally_compact radon_keep.
  by split.
have cut_value W O : cut W O = W (pre (pi @^-1` K `&` O)) by [].
have keep_value i O : keep (V_ i) (A i) O = V_ i (pre (pi @^-1` A i `&` O)).
  rewrite /measure_restrict cut_value; congr (V_ i _).
  apply/seteqP; split=> z; first by move=> [_ h].
  by move=> [hx hO]; split=> //; exact: (good i).2 _ hx.
split=> //.
apply: (allard_2_6_2_c count_D dense_D locally_compact
  (fun i => varifold_allard_radon (is_keep i))
  (allard_2_6_2_federer_to_allard measure_cut radon_cut)).2.
split; last first.
- move=> C compact_C.
  rewrite cut_value.
  have compact_KG := @grassmann_bundle_point_proper R n k K compact_K.
  have compact_KC : compact (pi @^-1` K `&` C).
    apply: (subclosed_compact _ compact_KG); last by move=> z [].
    exact: closedI (compact_closed (@metric_hausdorff R GB) compact_KG)
      (compact_closed (@metric_hausdorff R GB) compact_C).
  have compact_pre : compact (pre (pi @^-1` K `&` C)).
    exact: (@set_type_compact_preimage GB (pi @^-1` U) _ compact_KC
      (fun z hz => K_U _ hz.1)).
  have bound i : (keep (V_ i) (A i) C <= V_ i (pre (pi @^-1` K `&` C)))%E.
    rewrite keep_value; apply: (measure_mono (is_V_ i).1)=> z [hx hC].
    by split=> //; exact: (good i).2 _ hx.
  apply: limn_esup_le=> b large.
  apply: (filterS _ (limn_esup_lt (le_lt_trans (upper _ compact_pre) large)))=> i hi.
  exact: le_trans (bound i) (ltW hi).
- move=> O open_O.
  pose S := pre (pi @^-1` interior K `&` O).
  have open_base : open (pi @^-1` interior K).
    exact: ((continuousP pi).1 (@grassmann_bundle_point_continuous R n k) _ (open_interior K)).
  have open_S : open S.
    exact: ((continuousP _).1 (@metric_subset_inclusion_continuous R GB (pi @^-1` U))
      _ (openI open_base open_O)).
  have same : cut V O = V S.
    rewrite cut_value; apply/le_anti/andP; split.
    + have hcover : pre (pi @^-1` K `&` O) `<=` S `|` pre (pi @^-1` (K `\` interior K)).
        move=> z [Kz Oz]; case: (pselect (interior K (pi (inc z))))=> iz; [by left|by right].
      have h := measure_binary_cover is_V.1 hcover.
      by rewrite -allard_local_weightE boundary adde0 in h.
    + apply: (measure_mono is_V.1)=> z [iz Oz].
      by split=> //; exact: interior_subset iz.
  rewrite same; apply: limn_einf_ge=> c strict.
  have [b [e [cb [e0 large]]]] := @extended_sum_strict_real_upper_bounds R c%:E 0%E (V S)
    (ltac:(by rewrite ltey)) (ltac:(by rewrite lt0y)) (ltac:(by rewrite adde0)).
  have eventually_lower := limn_einf_gt (lt_le_trans large (lower S open_S)).
  have eventually_small : \forall i \near \oo, (weight (V_ i) (K `\` A i) < e%:E)%E.
    apply: limn_esup_lt; by rewrite lost.
  apply: (filterS2 _ _ eventually_lower eventually_small)=> i large_i small_i.
  have hcover : S `<=` pre (pi @^-1` A i `&` O) `|` pre (pi @^-1` (K `\` A i)).
    move=> z [iz Oz]; case: (pselect (A i (pi (inc z))))=> Az; first by left.
    right; split=> //; exact: interior_subset iz.
  have h := measure_binary_cover (is_V_ i).1 hcover.
  rewrite -keep_value -allard_local_weightE in h.
  rewrite leNgt; apply/negP=> smaller.
  have lower_sum := leeD (ltW smaller) (ltW small_i).
  have upper_sum : (c%:E + e%:E <= (b+e)%:E)%E.
    by rewrite -EFinD lee_fin lerD2r; move: cb; rewrite lte_fin=> /ltW.
  by move: (lt_le_trans large_i (le_trans h (le_trans lower_sum upper_sum))); rewrite ltxx.
Qed.

End CompactnessRestrictedLimit.
