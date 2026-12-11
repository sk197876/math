(** Allard (1972), 3.5(1)(c), printed p. 432, for M = U an open subset of
    R^n, “only if” half: if V ∈ IV_k(U), then Θ^k(‖V‖, a) is a positive
    integer for ‖V‖ almost all a. The open set U is the union of open sets
    O_j with O_j ⊆ K_j for compact sets K_j ⊆ U. The part of V over K_j is
    an integral varifold in R^n (Allard 3.5), so 3.5(1)(a) and 3.5(1)(c)
    for R^n give a positive integer density of its weight almost
    everywhere; at the points of O_j this weight and ‖V‖ have the same
    density, as they agree on the subsets of O_j. The densities are
    computed in R^n with the metric of the inner product; Allard’s
    results for R^n state them for the same metric written as the
    metric of the norm. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets cardinality
  functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MeasureUP MeasureBasic MeasurePushforward MeasureAlmostUP
  MeasureAlmostBasic MetricDensities PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardRectifiableStructure AllardIntegralDensity AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalIntegralCut AllardLocalVarifoldRestriction
  AllardLocalVarifoldOpenRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardLocalIntegralDensity.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).

(** Source for [local_varifold_weight_is_measure]: Allard 3.1, p. 429,
    with M = U: ‖V‖ is a measure. Supporting lemma. *)
Lemma local_varifold_weight_is_measure (U : set X) (V : set (L U) -> \bar R) :
  @allard_local_varifold R n k U V -> is_measure (local_varifold_weight V).
Proof.
move=> [measure_V _].
exact: measure_pushforward_is_measure (measure_pushforward_is_measure _ measure_V).
Qed.

(** Source for [local_varifold_weight_outside]: Allard 3.1, p. 429, with
    M = U: ‖V‖ vanishes on the subsets of the complement of U.
    Supporting lemma. *)
Lemma local_varifold_weight_outside (U : set X) (V : set (L U) -> \bar R) (A : set X) :
  @allard_local_varifold R n k U V -> A `<=` ~` U -> local_varifold_weight V A = 0%E.
Proof.
move=> [measure_V _] sub_A.
rewrite /local_varifold_weight /varifold_weight /allard_local_to_ambient /measure_pushforward.
have -> : (set_val : L U -> GB) @^-1` (pi @^-1` A) = set0.
  by apply/seteqP; split=> // z hz; exact: (sub_A _ hz (set_valP z)).
exact: measure_empty measure_V.
Qed.

(** Source for [local_varifold_weight_base_cut]: Allard 3.1 and 3.5,
    p. 431: the weight of the part of V over C ⊆ U agrees with ‖V‖ on the
    subsets of C. Supporting lemma. *)
Lemma local_varifold_weight_base_cut (U : set X) (V : set (L U) -> \bar R) (C A : set X) :
  A `<=` C -> varifold_weight (@allard_local_base_cut R n k U V C) A = local_varifold_weight V A.
Proof.
move=> sub_A; rewrite /local_varifold_weight /varifold_weight /measure_pushforward.
by apply: allard_local_base_cut_agreement=> z hz; exact: sub_A.
Qed.

(** Source for [allard_local_3_5_1_c]: Allard 3.5(1)(c), p. 432, “only
    if”, with M = U open: if V ∈ IV_k(U), then Θ^k(‖V‖, a) is a positive
    integer for ‖V‖ almost all a. Direct formalisation (local form of
    [allard_3_5_1_c_only_if] together with [allard_3_5_1_a_only_if]). *)
Theorem allard_local_3_5_1_c (U : set X) (V : set (L U) -> \bar R) :
  open U -> @is_local_integral_varifold R n k U V ->
  measure_almost_everywhere (local_varifold_weight V) [set x | exists q : nat,
    (0 < q)%N /\ partial_function_graph (metric_density k (local_varifold_weight V)) x (q%:R)%:E].
Proof.
move=> open_U integral_V; have is_V := integral_V.1.
set mu := local_varifold_weight V.
set good := [set x | exists q : nat, _].
have measure_mu : is_measure mu := local_varifold_weight_is_measure is_V.
have [K [O [K_prop O_prop _ cover]]] := open_set_compact_exhaustion open_U.
have split_bad : ~` good `<=` (~` U) `|` \bigcup_j (O j `&` ~` good).
  move=> x bad_x; case: (pselect (U x))=> [Ux|]; last by left.
  by right; have [j _ Oj] := cover x Ux; exists j.
apply: (measure_null_subset measure_mu split_bad).
apply: (measure_null_union measure_mu); first exact: local_varifold_weight_outside.
apply: (measure_null_countable_union measure_mu (countableP [set: nat]))=> j _.
have [compact_K K_U] := K_prop j; have [open_O O_K] := O_prop j.
set Vj := allard_local_base_cut V (K j).
have integral_j : is_integral_varifold Vj := allard_local_integral_cut open_U compact_K K_U
  integral_V.
have measure_j := (allard_3_1 (integral_varifold_rectifiable integral_j).1).1.
have natural_j := allard_3_5_1_c_only_if integral_j.
have positive_j := allard_3_5_1_a_only_if (integral_varifold_rectifiable integral_j).
have ae_j := measure_almost_everywhere_and measure_j natural_j positive_j.
have agree A : A `<=` O j -> varifold_weight Vj A = mu A.
  by move=> sub_A; apply: local_varifold_weight_base_cut; exact: subset_trans sub_A O_K.
rewrite -agree; last by move=> x [].
apply: (measure_null_subset measure_j) ae_j.
move=> x [Ox bad_x] [[q at_q] [[t [t_pos at_t]] _]]; apply: bad_x; exists q; split.
  have q_value := EFin_inj (partial_function_single_valued at_q at_t).
  by rewrite -(ltr_nat R 0 q) q_value.
by apply/(allard_density_local_agreement k open_O Ox agree).
Qed.

(** Source for [allard_local_density_at_least_one]: Allard 3.5(1)(c),
    p. 432, with M = U open: if V ∈ IV_k(U), then Θ^k(‖V‖, a) ≥ 1 for
    ‖V‖ almost all a ∈ U, the hypothesis of Menne (2010), 3.4, and of
    Menne (2009), 2.5. Consequence of [allard_local_3_5_1_c]. *)
Corollary allard_local_density_at_least_one (U : set X) (V : set (L U) -> \bar R) :
  open U -> @is_local_integral_varifold R n k U V ->
  measure_almost_everywhere_on (local_varifold_weight V) U
    [set x | exists2 t, partial_function_graph (metric_density k (local_varifold_weight V)) x t &
      (1 <= t)%E].
Proof.
move=> open_U integral_V.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
apply: (measure_null_subset measure_mu) (allard_local_3_5_1_c open_U integral_V).
move=> x [_ bad_x] [q [q_pos at_q]]; apply: bad_x; exists (q%:R)%:E=> //.
by rewrite lee_fin ler1n.
Qed.

End AllardLocalIntegralDensity.
