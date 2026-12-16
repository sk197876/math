(** OpenAI (2026), Lemma 2.10. A positive measure, multiplied
    by a weight and mapped to height space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra.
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
From OpenAI2026aer Require Import RealIntegrals WeightedImage ContactAction.

From Federer Require Import SummableIncreasingLimits GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalLimitStationary.
From OpenAI2026aer Require Import ProjectionMass BundleIntegrals IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section HeightAction.
Variables (R : realType) (X Y : topologicalType) (mu : set X -> \bar R).
Hypotheses (hm : is_measure mu) (rad : is_radon_measure mu).
Variables (w : X -> R) (z : X -> Y).
Local Notation line := (real_line_metric R).
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation pull f := (fun x : X => w x * f (z x)).
Local Notation one := (fun _ : Y => (1 : R)).

(** Source for [aer_height_action]: blueprint eq:lt:height-gaussian.
    The integral graph determines the value for each continuous
    multiplier used in the proof. *)
Definition aer_height_action (f : Y -> R) :=
  xget 0 [set b : R | int (pull f) b].
Local Notation act := aer_height_action.

(** Source for [aer_height_action_value]: blueprint eq:lt:height-gaussian. *)
Lemma aer_height_action_value (f : Y -> R) (a : R) :
  int (pull f) a -> act f = a.
Proof.
move=> fi.
have gi : int (pull f) (act f).
  exact (@xgetPex _ 0 [set u : R | int (pull f) u] (ex_intro _ a fi)).
exact (EFin_inj (measure_integral_unique gi fi)).
Qed.

Variable K : set Y.
Hypotheses (pos : forall x, 0 <= w x)
  (off : forall x, measure_support mu x -> ~ K (z x) -> w x = 0)
  (values : forall f : Y -> line, continuous f -> int (pull f) (act f)).

(** Source for [aer_height_action_bound]: blueprint eq:lt:height-gaussian.
    The norm bound uses only the total mass and the supremum of
    the multiplier over the image of the relevant support. *)
Theorem aer_height_action_bound :
  aer_contact_action K act (act one).
Proof.
have mass := @values one (@cst_continuous Y line 1).
constructor.
- apply: (aer_real_integral_nonnegative hm mass).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> x _.
  exact (mulr_ge0 (pos x) ler01).
- move=> f g cf cg; apply: aer_height_action_value.
  have sum := real_total_integral_add hm (@values f cf) (@values g cg).
  move: sum; congr (is_measure_integral _ (real_total_integrand _) _).
  by apply: funext=> x; rewrite mulrDr.
- move=> a f cf; apply: aer_height_action_value.
  have scale := real_total_integral_scale hm a (@values f cf).
  move: scale; congr (is_measure_integral _ (real_total_integrand _) _).
  by apply: funext=> x; rewrite mulrCA.
move=> f e cf ep bound; rewrite [leRHS]mulrC.
apply: (aer_integral_bound_on_support hm rad (@values f cf) mass)=> x sx.
rewrite normrM (ger0_norm (pos x)) mulr1 mulrC.
case: (pselect (K (z x)))=> kx.
- exact (ler_wpM2r (pos x) (bound _ kx)).
by rewrite (@off x sx kx) !mulr0.
Qed.
End HeightAction.
