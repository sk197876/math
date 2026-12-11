(** Allard (1972), 3.1, 4.2 and 6.1, pp. 429, 434–435 and 456–457.
    Restrictions of a varifold in an open set W of R^n. The restriction of
    a varifold V ∈ V_k(W) to a Borel subset of G_k(W) is a varifold in W.
    If two varifolds in W agree over an open set O, their weights, their
    total first variations and their densities agree over O. These facts
    are used for the varifolds V ⌞ {(x, S) : f(x) < t} in the proof of
    6.1. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricSubsetSeparability MetricClosedBalls MeasureUP MeasureBasic
  MeasureRestriction MeasurePushforward TopologicalBorel BorelRegularMeasureUP
  BorelRegularRestriction RadonMeasureUP RadonBorelRegularity CountableLocalFiniteMetricRadon
  ExtendedRealBoundsUP MeasureFamilySupremum MetricDensities PartialFunctionUP
  PositiveRadiusEventualCongruence.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures
  AllardFirstVariationFunctional AllardFirstVariationLocality AllardLocalVarifolds
  AllardLocalFirstVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [allard_density_local_agreement]: Federer 2.10.19, p. 181:
    the densities of two measures at a point agree when the measures agree
    on the subsets of an open neighbourhood of the point. Supporting
    lemma. *)
Lemma allard_density_local_agreement (R : realType) (X : metricType R) (k : nat)
    (mu nu : set X -> \bar R) (U : set X) (x : X) :
  open U -> U x -> (forall A, A `<=` U -> mu A = nu A) ->
  forall c, partial_function_graph (metric_density k mu) x c <->
    partial_function_graph (metric_density k nu) x c.
Proof.
move=> open_U in_U agree.
have [e e0 outside] := (metricType_numDomainType.nbhs_mdistP x U).1
  (open_nbhs_nbhs (conj open_U in_U)).
have ratios t : 0 < t < e -> metric_ball_density k mu x t = metric_ball_density k nu x t.
  move=> /andP [_ te].
  rewrite /metric_ball_density (agree (@metric_closed_ball R X x t)) //.
  by move=> y hy; exact: outside y (le_lt_trans hy te).
have [upper lower] := @positive_radius_limits_eventual_congr R
  (metric_ball_density k mu x) (metric_ball_density k nu x) e e0 ratios.
move=> c; rewrite !metric_density_graph /upper_metric_density /lower_metric_density upper lower.
reflexivity.
Qed.

Section AllardLocalVarifoldRestriction.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable W : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` W)).
Local Notation inc := (set_val : L -> GB).
Local Notation ambient V := (@allard_local_to_ambient R n k W V).
Local Notation weight V := (varifold_weight (ambient V)).
Local Notation variation V := (@allard_local_total_first_variation R n k W V).
Local Notation over O := [set z : L | O (inc z).1].

(** Source for [allard_local_varifold_restrict]: Allard 3.1, p. 429, and
    Federer 2.2.3, p. 62: the restriction of V ∈ V_k(W) to a Borel subset
    of G_k(W) is a Radon measure on G_k(W), hence a member of V_k(W).
    Supporting lemma. *)
Theorem allard_local_varifold_restrict (V : set L -> \bar R) (A : set L) :
  @allard_local_varifold R n k W V -> borel_set A ->
  @allard_local_varifold R n k W (measure_restrict V A).
Proof.
move=> [measure_V radon_V] borel_A.
have measure_VA := measure_restrict_is_measure measure_V A.
have regular_VA := borel_regular_restrict_borel measure_V (radon_borel_regular measure_V radon_V)
  borel_A.
have finite_VA K : compact K -> (measure_restrict V A K < +oo)%E.
  move=> compact_K.
  apply: le_lt_trans (radon_compact_finite radon_V compact_K).
  by apply: (measure_mono measure_V)=> z [].
have [D [countable_D dense_D]] :=
  @metric_subset_separable R GB (pi @^-1` W) (@grassmann_bundle_separable R n k).
have [C [U [compact_C [open_U [cover_C cover_U]]]]] :=
  @separable_locally_compact_compact_open_cover R L D countable_D dense_D
    (radon_locally_compact radon_V).
split=> //.
apply: (@countable_locally_finite_metric_radon R L _ C U measure_VA regular_VA
  (radon_locally_compact radon_V) finite_VA compact_C cover_C)=> //.
move=> j; split; first exact: (open_U j).1.
apply: le_lt_trans (finite_VA _ (compact_C j)).
exact: (measure_mono measure_VA) (open_U j).2.
Qed.

(** Source for [allard_local_restrict_sum]: Federer 2.1.2, p. 54: if A_1
    is V measurable and disjoint from A_2, then
    (V ⌞ A_1)(B) + (V ⌞ A_2)(B) ≤ V(B). Supporting lemma for 6.1(7). *)
Lemma allard_local_restrict_sum (V : set L -> \bar R) (A1 A2 : set L) :
  is_measure V -> measure_measurable V A1 -> A1 `&` A2 `<=` set0 ->
  forall B, (measure_restrict V A1 B + measure_restrict V A2 B <= V B)%E.
Proof.
move=> measure_V measurable_A1 disjoint B.
have split_A := measurable_A1 (B `&` (A1 `|` A2)).
have first_part : (B `&` (A1 `|` A2)) `&` A1 = A1 `&` B.
  apply/seteqP; split=> z; first by move=> [[hB _] hA]; split.
  by move=> [hA hB]; split=> //; split=> //; left.
have second_part : (B `&` (A1 `|` A2)) `\` A1 = A2 `&` B.
  apply/seteqP; split=> z.
  - by move=> [[hB [hA|hA]] hnA] //; split.
  - move=> [hA hB]; split; first by split=> //; right.
    by move=> hA1; exact: (disjoint z (conj hA1 hA)).
rewrite first_part second_part in split_A.
rewrite /measure_restrict -split_A.
apply: (measure_mono measure_V)=> z [hB _]; exact: hB.
Qed.

(** Source for [allard_local_agree_over]: agreement of two varifolds in W
    over an open set O, that is V(A) = V'(A) whenever A ⊆ π^{-1}[O].
    Definition. *)
Definition allard_local_agree_over (V V' : set L -> \bar R) (O : set X) : Prop :=
  forall A : set L, A `<=` over O -> V A = V' A.

(** Source for [allard_local_restrict_agree]: if π^{-1}[O] ∩ G_k(W) ⊆ A,
    then V ⌞ A agrees with V over O. Supporting lemma. *)
Lemma allard_local_restrict_agree (V : set L -> \bar R) (A : set L) (O : set X) :
  over O `<=` A -> allard_local_agree_over (measure_restrict V A) V O.
Proof.
move=> sub_A B sub_B; rewrite /measure_restrict; congr V.
by apply/seteqP; split=> z; [case | move=> hz; split=> //; exact: sub_A (sub_B z hz)].
Qed.

(** Source for [allard_local_weight_agree]: Allard 3.1, p. 429: varifolds
    agreeing over O have the same weight on the subsets of O. Supporting
    lemma. *)
Lemma allard_local_weight_agree (V V' : set L -> \bar R) (O : set X) :
  allard_local_agree_over V V' O -> forall B, B `<=` O -> weight V B = weight V' B.
Proof.
move=> agree B sub_B; rewrite /varifold_weight /allard_local_to_ambient /measure_pushforward.
by apply: agree=> z hz; exact: sub_B.
Qed.

(** Source for [allard_local_ambient_agree]: varifolds agreeing over O have
    images in G_k(R^n) agreeing on the subsets of π^{-1}[O]. Supporting
    lemma. *)
Lemma allard_local_ambient_agree (V V' : set L -> \bar R) (O : set X) :
  allard_local_agree_over V V' O ->
  forall A : set GB, A `<=` pi @^-1` O -> ambient V A = ambient V' A.
Proof.
move=> agree A sub_A; rewrite /allard_local_to_ambient /measure_pushforward.
by apply: agree=> z hz; exact: sub_A.
Qed.

(** Source for [allard_local_density_agree]: Federer 2.10.19, p. 181:
    varifolds agreeing over an open neighbourhood O of y have the same
    densities at y. Supporting lemma for 6.1(11). *)
Lemma allard_local_density_agree (V V' : set L -> \bar R) (O : set X) (y : X) :
  open O -> O y -> allard_local_agree_over V V' O ->
  forall c, partial_function_graph (metric_density k (weight V)) y c <->
    partial_function_graph (metric_density k (weight V')) y c.
Proof.
move=> open_O in_O agree.
apply: (@allard_density_local_agreement R X k _ _ O y open_O in_O).
exact: allard_local_weight_agree.
Qed.

(** Source for [allard_local_variation_agree]: Allard 4.2, pp. 434–435:
    varifolds in W agreeing over an open set O have the same total first
    variation on the subsets of O. The proof compares the compact
    restrictions defining ‖δV‖ and applies the locality of the first
    variation. Supporting lemma. *)
Theorem allard_local_variation_agree (V V' : set L -> \bar R) (O : set X) :
  @allard_local_varifold R n k W V -> @allard_local_varifold R n k W V' -> open O ->
  allard_local_agree_over V V' O -> forall B, B `<=` O -> variation V B = variation V' B.
Proof.
move=> is_V is_V' open_O agree B sub_B.
have componentwise (Z Z' : set L -> \bar R) :
    @allard_local_varifold R n k W Z -> @allard_local_varifold R n k W Z' ->
    allard_local_agree_over Z Z' O -> (variation Z B <= variation Z' B)%E.
  move=> is_Z is_Z' agree_Z.
  apply: (extended_real_supremum_least (measure_family_supremum_specification _ _ _)).
  move=> a [C [[compact_C sub_C] ->]].
  have cut_Z := allard_local_base_cut_varifold is_Z compact_C sub_C.
  have cut_Z' := allard_local_base_cut_varifold is_Z' compact_C sub_C.
  have open_G : open (interior C `&` O) := openI (open_interior C) open_O.
  have same_cut : forall A, A `<=` pi @^-1` (interior C `&` O) ->
      allard_local_base_cut Z C A = allard_local_base_cut Z' C A.
    move=> A sub_A.
    rewrite /allard_local_base_cut /allard_local_compact_cut /measure_pushforward
      /measure_restrict.
    apply: agree_Z=> z [_ hz]; exact: (sub_A _ hz).2.
  have value := @allard_first_variation_locality R n k _ _ _ cut_Z cut_Z' open_G same_cut
    (interior C `&` B).
  rewrite /measure_restrict value; last by move=> x [hC hB]; split=> //; exact: sub_B.
  apply: (@measure_family_supremum_component R X (set X)
    [set C : set X | compact C /\ C `<=` W]
    (fun D => measure_restrict (total_first_variation (allard_local_base_cut Z' D)) (interior D))
    C B (conj compact_C sub_C)).
apply/eqP; rewrite eq_le; apply/andP; split; first exact: componentwise.
by apply: componentwise=> // A sub_A; rewrite agree.
Qed.

End AllardLocalVarifoldRestriction.
