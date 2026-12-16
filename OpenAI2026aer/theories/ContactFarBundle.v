(** OpenAI (2026), Proposition 4.3. Restrict a weighted
    varifold to a Borel part of the bundle before projection. *)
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
From OpenAI2026aer Require Import RealIntegrals.

From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MeasureRestriction BorelRegularRestriction CountablyMeasurableUP
  CountablyFiniteDensityBorel MeasureDensityNullSets MeasureDensityUP
  MeasureNullModification CompactFiniteMeasurePushforward
  StructureEuclideanFiniteRadon.
From OpenAI2026aer Require Import WeightedImage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FarBundle.
Variables (R : realType) (X : metricType R).
Local Notation line := (real_line_metric R).
Variable mu : set X -> \bar R.
Hypotheses (mm : is_measure mu) (rm : is_radon_measure mu).
Variable w : X -> line.
Hypotheses (wn : forall x, 0 <= w x) (cw : continuous w).
Local Notation D := (measure_with_density mu (real_total_integrand w)).
Variable K : set X.
Hypothesis ck : compact K.

(** Source for [aer_contact_density_compact_finite]: blueprint
    eq:ct:separated-estimate. Test the weighted measure with
    the characteristic function of the compact set. *)
Lemma aer_contact_density_compact_finite : (D K < +oo)%E.
Proof.
pose f := @CharacteristicFunction.value R X K.
have law := @CharacteristicFunction.laws R X K.
have bk := closed_borel_set (compact_closed (@metric_hausdorff R X) ck).
have bf := (@borel_iff_characteristic_borel R X K).1 bk.
have span x : `|f x| <= 1.
  case: (pselect (K x))=> kx.
  - by rewrite /f (characteristic_on_set law kx) normr1.
  by rewrite /f (characteristic_off_set law kx) normr0 ler01.
have inside x (_ : measure_support mu x) (nz : f x != 0) : K x.
  case: (pselect (K x))=> // out.
  by rewrite /f (characteristic_off_set law out) eqxx in nz.
have cid0 : continuous (@id X) by move=> x; exact: cvg_id.
have [a [_ test]] := @aer_weighted_test R X X mu mm rm id cid0
  w wn cw K ck f 1 bf ler01 span inside.
have md := @aer_weighted_image_measure R X X mu mm id w wn.
have mk := @aer_weighted_image_borel R X X mu mm rm id cid0 w wn K bk.
have eqn : D K = a%:E := measure_integral_unique
  (aer_characteristic_integral md mk) test.
by rewrite eqn ltry.
Qed.

Variables (Y : topologicalType) (n : nat).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Variables (p : X -> Y) (q : Y -> Z) (B : set Y).
Local Notation image nu := (measure_pushforward q
  (measure_restrict (measure_pushforward p nu) B)).
Hypotheses (count : measure_countably_measurable mu setT)
  (keep : forall x, measure_support mu x -> (B (p x) <-> K x))
  (chart : exists g : X -> Z, continuous g /\
    forall x, B (p x) -> g x = q (p x)).

(** Source for [aer_contact_far_bundle]: blueprint eq:ct:separated-estimate.
    The two projections are onto the ambient base and then
    onto its coordinate space. The change to a compact
    restriction only removes a null part of the bundle. *)
Theorem aer_contact_far_bundle (A : set X) :
    borel_set A ->
    let F := image (measure_restrict D A) in
    [ /\ is_measure F, is_borel_regular_measure F, (F setT < +oo)%E,
      is_radon_measure F & forall U, (F U <= image D U)%E ].
Proof.
move=> ba F.
have pos := real_total_nonnegative_almost mm wn.
have law := measure_with_density_laws mu (real_total_integrand w).
have md := measure_with_density_is_measure mm pos.
have mw := aer_borel_real_integrand mm rm (continuous_borel_function cw).
have bd := countably_finite_density_borel_regular mm (radon_borel_regular mm rm)
  count law mw pos.
have ma := measure_restrict_is_measure md A.
have br := borel_regular_restrict_borel md bd ba.
have fa : (measure_restrict D A K < +oo)%E :=
  le_lt_trans (measure_mono md (@subIsetr X A K)) aer_contact_density_compact_finite.
have null := measure_density_null_set mm law (radon_support_complement_null mm rm).
have [g [cg agree]] := chart.
have same : F = measure_pushforward g (measure_restrict (measure_restrict D A) K).
  apply: funext=> U.
  change (D (A `&` (p @^-1` (B `&` (q @^-1` U)))) =
    D (A `&` (K `&` (g @^-1` U)))).
  apply: (@measure_null_modification_value R X D md _ _ _ null)=> x sx.
  have hit : measure_support mu x by apply: contrapT=> out; exact (sx out).
  split.
  - move=> [ax [bx ux]]; split=> //; split; first exact ((@keep x hit).1 bx).
    by rewrite /preimage /= (@agree x bx).
  move=> [ax [kx ux]].
  have bx := (@keep x hit).2 kx.
  split=> //; split=> //; by move: ux; rewrite /preimage /= (@agree x bx).
have [mf [bf ff]] : is_measure F /\ is_borel_regular_measure F /\
    (F setT < +oo)%E.
  rewrite same.
  exact (@compact_finite_continuous_pushforward R X Z _ ma br K g
    (@metric_hausdorff R Z) ck fa cg).
split=> //; first exact (structure_euclidean_finite_borel_radon mf bf ff).
move=> U; apply: (measure_mono md).
by move=> x [_ hx].
Qed.
End FarBundle.
