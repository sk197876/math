(** Kolasiński, Theorem 9.25, the last sentence of the proof.
    Translate the comparison graphs back and preserve the height
    excess of Definition 9.8, including its upper-integral convention. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MetricSubsetBackground RealMetricBackground MeasureUP MeasureBasic MeasurePushforward MeasureAlmostUP
  NumericalSum MeasureBijectionUP MeasureBijectionLaws MeasureBijectionIntegralTransport MeasureStepFunctionUP
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralGraphEquivalence MeasureBoundGraphEquivalence MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition PartialZeroExtension PartialZeroExtensionPrecomposition
  ExtendedPositivePower ExtendedRealOrderTopology InnerNearestUP.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalIntegralDensity
  AllardCompactnessStatement.
From MK2 Require Import HeightCylinderGeometry DecayExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UpperIntegralComparison.
Variables (R : realType) (S : choiceType) (mu nu : set S -> \bar R) (u v : S -> S).
Local Notation comp f := (partial_function_precompose u f).

Local Lemma height_upper_integral_precompose_le (f : partial_function S (extended_real_line R)) :
  is_measure mu -> is_measure_bijection mu nu u v ->
  (measure_upper_integral mu (comp f) <= measure_upper_integral nu f)%E.
Proof.
move=> measure_mu bij.
apply: (measure_upper_integral_specification nu f).2=> b [w [majorant value]].
have graph y x c : partial_function_graph (comp y) x c <-> partial_function_graph y (u x) c.
  by [].
have fibre (c : R) : partial_function_preimage (comp w) [set c] =
    u @^-1` (partial_function_preimage w [set c]).
  exact: partial_function_precompose_preimage.
have amount : is_measure_step_integral mu (comp w) b.
  rewrite /is_measure_step_integral -value; congr (numerical_sum _ _).
  apply: funext=> c; rewrite fibre; congr (_ * _)%E.
  exact: (congr1 (fun measure => measure (partial_function_preimage w [set c])) (measure_bijection_pushforward bij)).
have step : is_measure_step_function mu (comp w).
  constructor; last by exists b.
  - exact: ((@measure_bijection_measurable_iff R S S mu nu u v bij _ w).2
        (step_function_measurable majorant.1)).
  apply: sub_countable _ (step_function_countable_range majorant.1).
  apply: subset_card_le=> c [x hx].
  by exists (u x); apply/graph.
have full : measure_almost_everywhere mu (partial_step_upper_locus (comp w) (comp f)).
  have equal : partial_step_upper_locus (comp w) (comp f) = u @^-1` (partial_step_upper_locus w f) by [].
  rewrite equal /measure_almost_everywhere.
  change (measure_pushforward u mu (~` partial_step_upper_locus w f) = 0%E).
  by rewrite (measure_bijection_pushforward bij); exact: majorant.2.
exact: measure_upper_integral_bound (conj step full) amount.
Qed.

End UpperIntegralComparison.

Section UpperIntegralComparisonEquality.
Variables (R : realType) (S : choiceType) (mu nu : set S -> \bar R) (u v : S -> S).
Local Notation comp f := (partial_function_precompose u f).

Local Lemma height_upper_integral_precompose (f : partial_function S (extended_real_line R)) :
  is_measure mu -> is_measure nu -> is_measure_bijection mu nu u v ->
  measure_upper_integral mu (comp f) = measure_upper_integral nu f.
Proof.
move=> measure_mu measure_nu bij.
apply/eqP; rewrite eq_le; apply/andP; split.
- exact: height_upper_integral_precompose_le measure_mu bij.
have back := @height_upper_integral_precompose_le R S nu mu v u (comp f)
  measure_nu (measure_bijection_inverse bij).
have recovered : measure_upper_integral nu (partial_function_precompose v (comp f)) = measure_upper_integral nu f.
  apply: measure_upper_integral_graph_equivalent=> y z.
  change (partial_function_graph f (u (v y)) z <-> partial_function_graph f y z).
  by rewrite (measure_bijection_inverse_cancel bij).
by rewrite recovered in back.
Qed.

End UpperIntegralComparisonEquality.

Section DecayBetaTranslation.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation Loc U := (@metric_subset R GB (pi @^-1` U)).
Variables (a : X) (U : set X) (V : set (Loc U) -> \bar R).
Local Notation u := (fun x : X => (x-a : X)).
Local Notation v := (fun y : X => (a+y : X)).
Local Notation U0 := (v @^-1` U).
Variable W : set (Loc U0) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation nu := (local_varifold_weight W).
Variables (T : projection_grassmann R n m) (s : R) (M : set X).
Local Notation H := (v @` M).
Local Notation D U a M := (@mk2_9_8_nearest_cylinder R m l U T a s M).
Local Notation integrand A := (partial_function_total (fun z : X => extended_positive_power (federer1959_distance A z) 2)).

Theorem mk2_9_25_beta_translation :
  allard_local_varifold V -> allard_local_varifold W -> (forall S, nu S = mu (v @` S)) ->
  @mk2_9_8_beta R m l U T a s V H = @mk2_9_8_beta R m l U0 T (0:X) s W M.
Proof.
move=> is_V is_W image_weight.
have uv : cancel u v by move=> x; rewrite addrC subrK.
have vu : cancel v u by move=> y; rewrite [a+y]addrC addrK.
have translated (x y : X) : x-v y = u x-y by rewrite opprD addrA.
have weight_bij : is_measure_bijection mu nu u v.
  constructor=> //; apply: funext=> S; rewrite /measure_pushforward image_weight.
  have equal : u @^-1` S = v @` S.
    apply/seteqP; split=> x.
    - by move=> Hx; exists (u x); last rewrite uv.
    move=> [y Hy <-]; change (S (u (v y))).
    exact (eq_ind_r S Hy (vu y)).
  by rewrite equal.
have nearest x y : is_inner_nearest IP x H (v y) <-> is_inner_nearest IP (u x) M y.
  split.
  - move=> [member minimum]; split.
    + move: member=> [w Mw eq].
      exact (eq_ind w M Mw y (can_inj vu eq)).
    move=> z Mz; have Hz : H (v z) by exists z.
    by move: (minimum _ Hz); rewrite !translated.
  move=> [member minimum]; split; first by exists y.
  by move=> _ [w Mw <-]; rewrite !translated; exact: minimum.
have unp x : federer1959_unp H x <-> federer1959_unp M (u x).
  split.
  - move=> [y [ny unique]]; exists (u y); split.
    + apply/nearest; by rewrite uv.
    move=> z nz; have eq := unique _ ((nearest x z).2 nz).
    by rewrite -eq vu.
  move=> [y [ny unique]]; exists (v y); split; first exact: (nearest x y).2 ny.
  move=> z nz; rewrite -(uv z); congr (v _); apply: unique.
  apply/nearest; by rewrite uv.
have dist x : federer1959_distance H x = federer1959_distance M (u x).
  rewrite /federer1959_distance; congr (ereal_inf _).
  apply/seteqP; split=> value.
  - by move=> [_ [y My <-] <-]; exists y; last rewrite translated.
  move=> [y My <-]; exists (v y).
  - by exists y.
  exact (congr1 (fun d : X => (inner_norm IP d)%:E) (translated x y)).
have carrier : u @^-1` D U0 (0%R:X) M = D U a H.
  apply/seteqP; split=> x [[in_U on_C] nearest_x].
  - split; last exact: (unp x).2 nearest_x.
    split.
    + exact (eq_ind _ U in_U x (uv x)).
    by move: on_C; rewrite /mk2_closed_cylinder /mkset subr0.
  split; last exact: (unp x).1 nearest_x.
  split.
  - exact (eq_ind_r U in_U (uv x)).
  by move: on_C; rewrite /mk2_closed_cylinder /mkset subr0.
rewrite /mk2_9_8_beta /measure_subset_upper_integral.
congr mk2_9_8_normalised_excess.
rewrite -(@height_upper_integral_precompose R X mu nu u v _
  (local_varifold_weight_is_measure is_V) (local_varifold_weight_is_measure is_W) weight_bij).
apply: measure_upper_integral_graph_equivalent=> x b.
have commutes := @partial_zero_extension_precompose_graph X X (extended_real_line R) u 0%E (D U0 (0%R:X) M) (integrand M) x b.
rewrite commutes carrier.
case: (pselect (D U a H x))=> on_D.
- rewrite !partial_function_zero_extension_on //.
  change (extended_positive_power (federer1959_distance H x) 2 = b <->
    extended_positive_power (federer1959_distance M (u x)) 2 = b).
  by rewrite dist.
by rewrite !partial_function_zero_extension_off.
Qed.

End DecayBetaTranslation.

Section DecayBetaTranslationSimilarity.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation Loc U := (@metric_subset R GB (pi @^-1` U)).
Variables (a : X) (U : set X) (V : set (Loc U) -> \bar R) (shift : X -> X).
Local Notation U0 := (shift @^-1` U).
Variable W : set (Loc U0) -> \bar R.
Variables (T : projection_grassmann R n m) (s : R) (M : set X).

Lemma mk2_9_25_beta_translation_for_similarity :
  shift = (fun y : X => (a+y : X)) ->
  allard_local_varifold V -> allard_local_varifold W ->
  (forall S, local_varifold_weight W S = local_varifold_weight V (shift @` S)) ->
  @mk2_9_8_beta R m l U T a s V (shift @` M) = @mk2_9_8_beta R m l U0 T (0:X) s W M.
Proof.
move=> shift_E; subst shift.
exact: (@mk2_9_25_beta_translation R m l a U V W T s M).
Qed.

End DecayBetaTranslationSimilarity.
