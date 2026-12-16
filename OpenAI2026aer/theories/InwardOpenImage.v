(** OpenAI (2026), Lemma 8.1. Localisation of both projected energy measures. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology lra.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialFunctionPrecomposition MeasureUP MeasureBasic MeasurePushforward
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP SummableRealFunctionUP CharacteristicFunctionUP
  CharacteristicFunctionSealed BVCurveMeasurable BorelFunctionUP BorelFunctionBasic
  MeasurableRealEmbedding.
From mathcomp Require Import normedtype.
From Federer Require Import SummableRealArithmetic MeasureIntegralAlmostEquality
  PushforwardIntegral StieltjesDistributionFunction BoundedSubsetSummability
  MeasurableGraphEquivalence RadonBorelRegularity MeasurableTotalBasic
  BorelRegularMeasureUP.

From Federer Require Import MeasureDensity RealFiniteDensityIntegral
  PartialExtendedOrderLoci CompactMaximum BorelFiniteRealProduct
  RealTotalCharacteristicBounds.
From Federer Require Import MeasureSupport RadonMeasureUP RadonSupport TopologicalBorel.
From Federer Require Import PushforwardMeasurableSets MeasureFiniteCharacteristicIntegral
  MeasureIntegralUniqueness CharacteristicBorel.
From OpenAI2026aer Require Import RealIntegrals WeightedImage ConfigurationSum.
From Federer Require Import LatticeL1ApproximationLaws.

From Federer Require Import MeasureRestriction RealSubsetIntegralGraph RestrictedIntegralIdentity
  RadonWeightedPushforwardIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardOpenImage.
Variables (R : realType) (X Y Z : topologicalType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (mm : is_measure mu) (rm : is_radon_measure mu)
  (mn : is_measure nu) (rn : is_radon_measure nu).
Variables (p : X -> Z) (q : Y -> Z).
Local Notation line := (real_line_metric R).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (w : X -> line) (v : Y -> line) (O K : set X).
Hypotheses (cp : continuous p) (cq : continuous q)
  (wn : forall x, 0 <= w x) (cw : continuous w)
  (vn : forall y, 0 <= v y) (cv : continuous v)
  (mo : measure_measurable mu O) (ck : compact K).
Local Notation D := (measure_pushforward p (measure_with_density mu (real_total_integrand w))).
Local Notation D0 := (measure_pushforward q (measure_with_density nu (real_total_integrand v))).
Variable i : Y -> X.
Hypotheses (same : measure_pushforward i nu = measure_restrict mu O)
  (point : forall y, q y = p (i y)) (value : forall y, v y = w (i y)).


(** Source for [aer_inward_open_image_integral]: blueprint eq:in:bulksigned.
    Compose with the inclusion of bundles and use the integral
    formula for a restricted measure. The integrand on the
    larger bundle vanishes outside the smaller one. *)
Lemma aer_inward_open_image_integral (g : Z -> line) (a : R) :
  is_borel_function g -> (forall x, ~ O x -> g (p x) = 0) ->
  int mu (fun x => g (p x)*w x) a -> int nu (fun y => g (q y)*v y) a.
Proof.
move=> bg off test.
pose f x := g (p x)*w x.
have eqn : (fun y => g (q y)*v y) = (fun y => f (i y)).
  by apply: funext=> y; rewrite point value.
have meas : is_measure_measurable_function nu (real_total_integrand (fun y => f (i y))).
  rewrite -eqn; exact (aer_borel_real_integrand mn rn (borel_finite_real_product
    (borel_function_composition (continuous_borel_function cq) bg)
    (continuous_borel_function cv))).
rewrite eqn; apply: (@real_total_pushforward_integral_iff R Y X nu mn i f meas _).2.
rewrite same; apply: (@restricted_integral_zero_extension_iff R X mu mm O _ _ mo).2.
have zero x (out : ~ O x) : f x = 0 by rewrite /f (off x out) mul0r.
exact ((@real_subset_integral_total R X mu O f f _ (fun _ _ => erefl) zero).2 test).
Qed.

(** Source for [aer_inward_open_image_test]: blueprint eq:in:bulksigned.
    Use compactness over the support of the test to identify
    the integral before projection. *)
Theorem aer_inward_open_image_test (g : Z -> line) (C a : R) :
  is_borel_function g -> 0 <= C -> (forall z, `|g z| <= C) ->
  (forall x, ~ O x -> g (p x) = 0) ->
  (forall x, measure_support mu x -> g (p x) != 0 -> K x) ->
  int D g a -> int D0 g a.
Proof.
move=> bg cn bound off inside test.
have [b [src projected]] := @aer_weighted_test R X Z mu mm rm p cp w wn cw K ck
  g C bg cn bound inside.
have eqn := EFin_inj (measure_integral_unique projected test).
rewrite -eqn.
exact (@aer_weighted_image_integral R Y Z nu mn rn q cq v vn cv g b bg
  (aer_inward_open_image_integral bg off src)).
Qed.

Local Notation chi := (@CharacteristicFunction.value R Z).
Local Notation law := (@CharacteristicFunction.laws R Z).

(** Source for [aer_inward_open_image_mass]: blueprint eq:sx:signed:small.
    In particular the masses of the two charges on a closed
    subpatch are preserved under the open restriction. *)
Theorem aer_inward_open_image_mass (B : set Z) :
  borel_set B -> (forall x, B (p x) -> O x) ->
  (forall x, measure_support mu x -> B (p x) -> K x) -> D0 B = D B.
Proof.
move=> bb active keep.
have bg := (@borel_iff_characteristic_borel R Z B).1 bb.
have span z : `|chi B z| <= 1.
  case: (pselect (B z))=> bz.
  - by rewrite (characteristic_on_set (law _) bz) normr1.
  by rewrite (characteristic_off_set (law _) bz) normr0 ler01.
have off x (out : ~ O x) : chi B (p x) = 0.
  apply: (characteristic_off_set (law _))=> hit; exact (out (active _ hit)).
have inside x (sx : measure_support mu x) (nz : chi B (p x) != 0) : K x.
  apply: (keep x sx); case: (pselect (B (p x)))=> // out.
  by rewrite (characteristic_off_set (law _) out) eqxx in nz.
have [a [src first]] := @aer_weighted_test R X Z mu mm rm p cp w wn cw K ck
  (chi B) 1 bg ler01 span inside.
have second := aer_inward_open_image_test bg ler01 span off inside first.
have md := @aer_weighted_image_measure R X Z mu mm p w wn.
have md0 := @aer_weighted_image_measure R Y Z nu mn q v vn.
have mb := @aer_weighted_image_borel R X Z mu mm rm p cp w wn B bb.
have mb0 := @aer_weighted_image_borel R Y Z nu mn rn q cq v vn B bb.
by rewrite (measure_integral_unique (aer_characteristic_integral md0 mb0) second)
  (measure_integral_unique (aer_characteristic_integral md mb) first).
Qed.
End InwardOpenImage.
