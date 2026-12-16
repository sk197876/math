(** OpenAI (2026), Lemma 8.1. The integrated local energy estimate. *)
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
From OpenAI2026aer Require Import RealIntegrals WeightedImage ConfigurationSum IntegralCauchy.
From Federer Require Import LatticeL1ApproximationLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCutIntegral.
Variables (R : realType) (X Y : topologicalType) (mu : set X -> \bar R).
Hypotheses (hm : is_measure mu) (rad : is_radon_measure mu).
Variable p : X -> Y.
Hypothesis cp : continuous p.
Local Notation line := (real_line_metric R).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (B : set Y) (K : set X).
Hypotheses (bb : borel_set B) (ck : compact K)
  (keep : forall x, measure_support mu x -> B (p x) -> K x).
Local Notation chi := (@CharacteristicFunction.value R Y B).
Local Notation law := (@CharacteristicFunction.laws R Y B).
Local Notation D w := (measure_pushforward p (measure_with_density mu (real_total_integrand w))).


(** Source for [aer_inward_cut_image]: blueprint eq:in:localdensity.
    Transfer a nonnegative weighted charge of a cell to the
    bundle. Its preimage on the support lies in a compact set. *)
Lemma aer_inward_cut_image (w : X -> line) :
  (forall x, 0 <= w x) -> continuous w ->
  exists a : R, int mu (fun x => chi (p x)*w x) a /\ D w B = a%:E.
Proof.
move=> wn cw.
have cap y : `|chi y| <= 1.
  case: (pselect (B y))=> by0.
  - by rewrite (characteristic_on_set law by0) normr1.
  by rewrite (characteristic_off_set law by0) normr0.
have inside x (sx : measure_support mu x) (nz : chi (p x) != 0) : K x.
  apply: (@keep x sx); case: (pselect (B (p x)))=> // out.
  by rewrite (characteristic_off_set law out) eqxx in nz.
have [a [ia va]] := @aer_weighted_test R X Y mu hm rad p cp w wn cw K ck
  chi 1 ((@borel_iff_characteristic_borel R Y _).1 bb) ler01 cap inside.
have md := @aer_weighted_image_measure R X Y mu hm p w wn.
have mb := @aer_weighted_image_borel R X Y mu hm rad p cp w wn _ bb.
exists a; split=> //.
exact (measure_integral_unique (aer_characteristic_integral md mb) va).
Qed.

Variables (e w : X -> line) (A : set X).
Hypotheses (en : forall x, 0 <= e x) (ce : continuous e)
  (wn : forall x, 0 <= w x) (cw : continuous w)
  (ma : measure_measurable mu A).
Local Notation test := (@CharacteristicFunction.value R X A).

(** Source for [aer_inward_cut_integral]: blueprint eq:in:localdensity.
    Cancel the first variation in the integrated inequality.
    It suffices to bound the mass in a single ambient ball. *)
Theorem aer_inward_cut_integral (g : X -> R) (C b : R) :
  int mu g 0 -> 0 <= C -> (mu A <= b%:E)%E ->
  (forall x, measure_support mu x ->
    chi (p x)*e x+chi (p x)*w x <= 4*g x+C*test x) ->
  (D e B + D w B <= (C*b)%:E)%E.
Proof.
move=> ig cn mass bound.
have [u [iu vu]] := aer_inward_cut_image en ce.
have [v [iv vv]] := aer_inward_cut_image wn cw.
have fin : mu A \is a fin_num.
  rewrite ge0_fin_numE; last exact (measure_nonnegative hm _).
  exact (le_lt_trans mass (ltry _)).
have ia : int mu test (fine (mu A)).
  by rewrite (fineK fin); exact (aer_characteristic_integral hm ma).
have le : fine (mu A) <= b by rewrite -lee_fin (fineK fin).
have integ := real_total_integral_add hm (real_total_integral_scale hm 4 ig)
  (real_total_integral_scale hm C ia).
rewrite vu vv -EFinD lee_fin.
have low := real_total_integral_add hm iu iv.
have support := radon_support_complement_null hm rad.
have comp := aer_real_integral_le_ae hm low integ
  (@measure_almost_everywhere_mono R X mu hm (measure_support mu) _ bound support).
by rewrite mulr0 add0r in comp; exact (le_trans comp (ler_wpM2l cn le)).
Qed.
End InwardCutIntegral.
