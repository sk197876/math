(** Allard (1972), 3.1, p. 429, with M = U an open subset of R^n. The
    weight ‖V‖ of a varifold V in U, regarded as a measure over R^n
    vanishing off U ([local_varifold_weight]), measures the Borel sets and
    is Borel regular in the sense of Federer 2.2.3, p. 61. If moreover
    ‖V‖(U) < ∞, then ‖V‖ belongs to the class M of Federer 2.9.1, p. 152.

    For Borel regularity, U is exhausted by compact sets K_j (Allard
    2.6(2)). The weight of the part of V over K_j is a Radon measure over
    R^n by 3.1 and agrees with ‖V‖⌞K_j. A Borel hull of a set A is
    assembled from Borel hulls of the sets A ∩ K_j for these measures and
    from the complement of U, which is ‖V‖ null; the estimate of its
    measure uses Federer 2.1.5(1), p. 55.

    The file also contains the comparison H^k(B) ≤ ‖V‖(B) for V ∈ IV_k(R^n)
    with ‖V‖(R^n) < ∞ and Θ^{*k}(‖V‖, x) > 0 for x ∈ B (Allard 3.5 and
    Federer 2.10.19(4)), used in Menne (2012), proof of 5.7(7), p. 32. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal cardinality topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MeasureUP MeasureBasic MeasureSplit MeasurePushforward
  MeasureRestriction PushforwardMeasurableSets RadonMeasureUP RadonBorelRegularity
  BorelRegularMeasureUP TopologicalBorel ContinuousBorelPreimages MeasureContinuityBelow
  StieltjesContinuityPoints CoveringFamilyUP MeasureDerivationContext BorelFamilyBasic
  MetricClosedBalls MetricDensities MetricDensityZero PartialFunctionUP NonnegativeSum
  NonnegativeSumImageBound HausdorffMeasure HausdorffSphericalComparison
  SphericalMetricDensityTheorems MeasureAlmostUP PositiveRadiusLimits
  PositiveRadiusEventualCongruence.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalVarifoldOpenRestriction AllardRectifiableSeries
  AllardRectifiableSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [metric_densities_local_congr]: Federer 2.10.19, p. 181:
    the upper and lower densities of two measures at x agree if the
    measures agree on the closed balls B(x, r) with 0 < r < d. Supporting
    lemma. *)
Lemma metric_densities_local_congr (R : realType) (X : metricType R) (k : nat)
    (mu nu : set X -> \bar R) (x : X) (d : R) :
  0 < d -> (forall r, 0 < r < d -> mu (metric_closed_ball x r) = nu (metric_closed_ball x r)) ->
  upper_metric_density k mu x = upper_metric_density k nu x /\
  lower_metric_density k mu x = lower_metric_density k nu x.
Proof.
move=> d0 agree.
have h1 r : 0 < r < d -> (metric_ball_density k mu x r <= metric_ball_density k nu x r)%E.
  by move=> hr; rewrite /metric_ball_density agree.
have h2 r : 0 < r < d -> (metric_ball_density k nu x r <= metric_ball_density k mu x r)%E.
  by move=> hr; rewrite /metric_ball_density agree.
have [hl1 hu1] := positive_radius_limits_eventual_comparison d0 h1.
have [hl2 hu2] := positive_radius_limits_eventual_comparison d0 h2.
by split; apply/eqP; rewrite eq_le ?hu1 ?hu2 ?hl1 ?hl2.
Qed.

Section AllardLocalWeightRegularity.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation weight V := (@local_varifold_weight R n k U V).

(** Source for [allard_local_weightE]: Allard 3.1, p. 429:
    ‖V‖(A) = V(G_k(U) ∩ {(x, S) : x ∈ A}). Supporting lemma. *)
Lemma allard_local_weightE (V : set L -> \bar R) (A : set X) :
  weight V A = V ((fun z : L => pi (inc z)) @^-1` A).
Proof. by []. Qed.

(** Source for [allard_local_weight_is_measure]: Federer 2.1.2, p. 54:
    ‖V‖ is a measure over R^n. Supporting lemma. *)
Lemma allard_local_weight_is_measure (V : set L -> \bar R) :
  allard_local_varifold V -> is_measure (weight V).
Proof.
move=> [measure_V _].
exact: measure_pushforward_is_measure (measure_pushforward_is_measure inc measure_V).
Qed.

Local Lemma point_continuous : continuous (fun z : L => pi (inc z)).
Proof.
move=> z; apply: continuous_comp.
- exact: (@metric_subset_inclusion_continuous R GB (pi @^-1` U)).
- exact: grassmann_bundle_point_continuous.
Qed.

(** Source for [allard_local_weight_borel_measurable]: Federer 2.2.3,
    p. 61, and 2.1.2, p. 54: the Borel subsets of R^n are ‖V‖
    measurable, since their preimages in G_k(U) are Borel sets.
    Supporting lemma. *)
Theorem allard_local_weight_borel_measurable (V : set L -> \bar R) (A : set X) :
  allard_local_varifold V -> borel_set A -> measure_measurable (weight V) A.
Proof.
move=> [measure_V radon_V] borel_A.
do 2 apply: pushforward_measurable_from_preimage.
apply: (borel_regular_borel_measurable measure_V (radon_borel_regular measure_V radon_V)).
exact: (continuous_borel_preimage point_continuous borel_A).
Qed.

(** Source for [allard_local_base_cut_weight]: Allard 3.1, p. 429: the
    weight of the part of V over C is ‖V‖⌞C. Supporting lemma. *)
Lemma allard_local_base_cut_weight (V : set L -> \bar R) (C A : set X) :
  varifold_weight (allard_local_base_cut V C) A = weight V (A `&` C).
Proof.
rewrite /allard_local_base_cut /allard_local_compact_cut /local_varifold_weight
  /varifold_weight /allard_local_to_ambient /measure_pushforward /measure_restrict.
by congr V; apply/seteqP; split=> z /= [].
Qed.

(** Source for [allard_local_weight_null_outside]: Allard 3.1, p. 429:
    ‖V‖(R^n ∖ U) = 0. Supporting lemma. *)
Lemma allard_local_weight_null_outside (V : set L -> \bar R) (A : set X) :
  allard_local_varifold V -> A `<=` ~` U -> weight V A = 0%E.
Proof.
move=> [measure_V _] sub_A; rewrite allard_local_weightE.
have -> : (fun z : L => pi (inc z)) @^-1` A = set0.
  by apply/seteqP; split=> // z hz; exact: (sub_A _ hz (set_valP z)).
exact: measure_empty.
Qed.

(** Source for [allard_local_weight_borel_regular]: Federer 2.2.3, p. 61,
    for ‖V‖ with V ∈ V_k(U), U open: ‖V‖ is Borel regular. Supporting
    lemma. *)
Theorem allard_local_weight_borel_regular (V : set L -> \bar R) :
  open U -> allard_local_varifold V -> is_borel_regular_measure (weight V).
Proof.
move=> open_U is_V.
have measure_mu := allard_local_weight_is_measure is_V.
split.
  by move=> O open_O; exact: allard_local_weight_borel_measurable is_V (open_borel_set open_O).
move=> A.
have [K [O [K_U open_O O_mono O_cover]]] := open_set_compact_exhaustion open_U.
have cut_regular j : is_borel_regular_measure (varifold_weight (allard_local_base_cut V (K j))).
  have [measure_j radon_j] := allard_3_1 (allard_local_base_cut_varifold is_V (K_U j).1 (K_U j).2).
  exact: radon_borel_regular measure_j radon_j.
have /choice [Bh hBh] : forall j, exists B,
    (A `&` K j) `<=` B /\ borel_set B /\
    varifold_weight (allard_local_base_cut V (K j)) (A `&` K j) =
      varifold_weight (allard_local_base_cut V (K j)) B.
  by move=> j; exact: borel_regular_cover (cut_regular j) (A `&` K j).
pose D (j : nat) : set X := \bigcap_(l in [set l | (j <= l)%N]) (Bh l `&` K l).
have closed_K j : closed (K j) := compact_closed (@metric_hausdorff R X) (K_U j).1.
have borel_D j : borel_set (D j).
  apply: borel_set_countable_intersection; first exact: countableP.
    by exists j; rewrite /= leqnn.
  move=> l _; apply: (borel_family_binary_intersection (borel_sets_family X)).
    exact: (hBh l).2.1.
  exact: closed_borel_set (closed_K l).
have D_mono i j : (i <= j)%N -> D i `<=` D j.
  by move=> ij x hx l jl; apply: hx; rewrite /= (leq_trans ij jl).
have D_bound j : (weight V (D j) <= weight V A)%E.
  apply: le_trans (_ : weight V (Bh j `&` K j) <= _)%E.
    by apply: (measure_mono measure_mu)=> x hx; apply: hx; rewrite /= leqnn.
  rewrite -allard_local_base_cut_weight -(hBh j).2.2 allard_local_base_cut_weight.
  by apply: (measure_mono measure_mu)=> x [[]].
exists (~` U `|` \bigcup_j D j); split; [|split].
- move=> x Ax; case: (pselect (U x))=> [Ux|]; last by left.
  have [j _ Ojx] := O_cover x Ux; right; exists j=> // l jl.
  have Klx : K l x by apply: (open_O l).2; exact: O_mono jl x Ojx.
  by split=> //; apply: (hBh l).1.
- apply: (borel_family_binary_union (borel_sets_family X)).
    exact: borel_set_complement (open_borel_set open_U).
  by apply: borel_set_countable_union; [exact: countableP | move=> j _; exact: borel_D].
- apply/eqP; rewrite eq_le; apply/andP; split.
    apply: (measure_mono measure_mu)=> x Ax; case: (pselect (U x))=> [Ux|]; last by left.
    have [j _ Ojx] := O_cover x Ux; right; exists j=> // l jl.
    have Klx : K l x by apply: (open_O l).2; exact: O_mono jl x Ojx.
    by split=> //; apply: (hBh l).1.
  apply: le_trans (measure_union_le _ _ measure_mu) _.
  rewrite (allard_local_weight_null_outside is_V (fun x hx => hx)) add0e.
  have increases := measure_continuity_below measure_mu
    (fun j => allard_local_weight_borel_measurable is_V (borel_D j)) D_mono.
  exact: extended_increases_to_le_bound increases D_bound.
Qed.

(** Source for [allard_local_weight_derivation_measure]: Federer 2.9.1,
    p. 152: if V ∈ V_k(U), U is open and ‖V‖(U) < ∞, then ‖V‖ is a Borel
    regular measure over R^n which is finite on all bounded sets.
    Supporting lemma. *)
Theorem allard_local_weight_derivation_measure (V : set L -> \bar R) :
  open U -> allard_local_varifold V -> (weight V U < +oo)%E ->
  is_derivation_measure (weight V).
Proof.
move=> open_U is_V finite_U; split.
- exact: allard_local_weight_is_measure.
- exact: allard_local_weight_borel_regular.
- move=> A _; apply: le_lt_trans _ finite_U.
  rewrite !allard_local_weightE; apply: (measure_mono is_V.1)=> z _.
  exact: set_valP z.
Qed.

End AllardLocalWeightRegularity.

Section AllardIntegralHausdorffBound.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation HK := (@hausdorff_measure R X k).

(** Source for [allard_integral_hausdorff_weight_bound]: Allard 3.5,
    p. 431, and Federer 2.10.19(4), p. 181: if V = Σ_i c_i v(E_i) ∈ IV_k(R^n),
    ‖V‖(R^n) < ∞ and Θ^{*k}(‖V‖, x) > 0 for x ∈ B, then
    H^k(B) ≤ ‖V‖(B). Indeed H^k(B ∩ ⋃_i E_i) ≤ Σ_i c_i H^k(E_i ∩ B) = ‖V‖(B),
    and B ∖ ⋃_i E_i is a ‖V‖ null set on which Θ^{*k}(‖V‖, ·) > 0, hence an
    S^k null set by 2.10.19(4). Supporting lemma. *)
Theorem allard_integral_hausdorff_weight_bound (V : set GB -> \bar R) (B : set X) :
  is_integral_varifold V -> (varifold_weight V setT < +oo)%E ->
  (forall x, B x -> (0 < upper_metric_density k (varifold_weight V) x)%E) ->
  (HK B <= varifold_weight V B)%E.
Proof.
move=> [is_V [c [E [W [c_pos locrect_E set_W decomposition]]]]] finite_V positive_B.
have weightE := rectifiable_varifold_weight locrect_E set_W decomposition.
have [measure_mu radon_mu] := allard_3_1 is_V.
have regular_mu := radon_borel_regular measure_mu radon_mu.
have measure_H := @hausdorff_measure_is_measure R X k.
pose Z := B `\` \bigcup_i E i.
have null_Z : varifold_weight V Z = 0%E.
  rewrite weightE /rectifiable_sum_measure.
  have -> : (fun i => (((c i)%:R : R)%:E * HK (E i `&` Z))%E) = fun _ => 0%E.
    apply: funext=> i; have -> : E i `&` Z = set0.
      by apply/seteqP; split=> // x [Ex [_ outside]]; apply: outside; exists i.
    by rewrite (measure_empty measure_H) mule0.
  exact: nonnegative_sum_zero.
have [Hl [Z_Hl [borel_Hl Hl_null]]] := borel_regular_cover regular_mu Z.
rewrite null_Z in Hl_null.
pose A := ~` Hl.
have measurable_A : measure_measurable (varifold_weight V) A.
  exact: (borel_regular_borel_measurable measure_mu regular_mu (borel_set_complement borel_Hl)).
have finite_A : (varifold_weight V A < +oo)%E.
  by apply: le_lt_trans finite_V; exact: measure_mono measure_mu _ _ (subsetT A).
have restrictE : measure_restrict (varifold_weight V) A = varifold_weight V.
  apply: funext=> S; rewrite /measure_restrict; apply/eqP; rewrite eq_le; apply/andP; split.
    by apply: (measure_mono measure_mu)=> x [].
  apply: le_trans (measure_binary_cover measure_mu (_ : S `<=` (A `&` S) `|` Hl)) _.
    by move=> x Sx; case: (pselect (Hl x))=> [|nHl]; [right | left].
  rewrite -Hl_null adde0.
  by apply: (measure_mono measure_mu)=> x [].
have zero_density := federer_2_10_19_4 k measure_mu regular_mu measurable_A finite_A.
have SZ : spherical_measure k Z = 0%E.
  apply/eqP; rewrite eq_le measure_nonnegative ?andbT; last exact: spherical_measure_is_measure.
  rewrite -zero_density; apply: (measure_mono (@spherical_measure_is_measure R X k))=> x Zx.
  split; first by rewrite /A setCK; exact: Z_Hl.
  rewrite /= restrictE=> /(metric_density_zero_iff_upper_zero k x measure_mu) zero.
  by have := positive_B x Zx.1; rewrite zero ltxx.
have HZ : HK Z = 0%E.
  apply/eqP; rewrite eq_le measure_nonnegative ?andbT //.
  by rewrite -SZ; exact: hausdorff_measure_le_spherical_measure.
apply: le_trans (measure_binary_cover measure_H (_ : B `<=` (B `&` \bigcup_i E i) `|` Z)) _.
  by move=> x Bx; case: (pselect ((\bigcup_i E i) x))=> [|nE]; [left | right].
rewrite HZ adde0.
have countable_F : countable ((fun i => E i `&` B) @` [set: nat]).
  exact: sub_countable (card_image_le _ _) (countableP setT).
apply: le_trans (measure_countable_cover measure_H countable_F _) _.
  by move=> x [Bx [i _ Ex]]; exists (E i `&` B); [exists i | split].
have image := @nonnegative_sum_image_bound R nat (set X) setT (fun i => E i `&` B) HK
  (fun i _ => measure_nonnegative measure_H _).
apply: le_trans image _.
rewrite weightE /rectifiable_sum_measure; apply: nonnegative_sum_mono=> i _.
rewrite -[X in (X <= _)%E]mul1e; apply: lee_wpmul2r; first exact: measure_nonnegative measure_H _.
by rewrite lee_fin ler1n c_pos.
Qed.

End AllardIntegralHausdorffBound.
