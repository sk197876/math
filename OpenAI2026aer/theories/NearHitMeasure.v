(** OpenAI (2026), Proposition 4.3. The positive control in the
    local Euclidean comparison. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  NonnegativeSumSupport.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  MeasureRestriction TopologicalBorel RealTotalCharacteristicBounds.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactTransfer ContactBorelSource ContactMeasure
  LocalisationBackground ContactProbability.
From Federer Require Import MeasurePushforward PushforwardMeasurableSets
  BorelRegularMeasureUP RadonBorelRegularity RadonMeasureUP
  BorelFunctionUP BorelFunctionBasic RadonWeightedPushforwardIntegral.

From Federer Require Import MonotoneDaniellIntegralUP.
From OpenAI2026aer Require Import ContactNodeMass ContactRoom NearHitKernel
  ContactAction ContactRadon LocalisationSigned NearHitCutoff GaussianProbes GaussianCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section NearHitMeasure.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variable Y : metricType R.
Variable j : Y -> X.
Variable tau : set Y -> \bar R.
Hypothesis cy : compact (@setT Y).
Hypothesis cj : continuous j.
Hypothesis mt : is_measure tau.
Hypothesis rt : is_radon_measure tau.
Local Notation image := (measure_pushforward j tau).

Variables (l : R) (x : X).
Hypothesis lp : 0 < l.
Local Notation G t := (fun y => @aer_gaussian R V x t n (j y)).
Local Notation K := (@aer_contact_gaussian R n l).
Local Notation F := (@aer_contact_average R n K).
Local Notation W s := (F image (x,s)).
Local Notation B := (radon_value tau).
Local Notation one := (fun _ : Y => (1 : R)).

(** Source for [aer_near_hit_majorant]: blueprint
    eq:ct:contact-envelope and eq:ct:nearhit-bank. The
    uncut Gaussian on the representatives lies between
    zero and the periodised kernel. *)
Lemma aer_near_hit_majorant (s : R) :
  0 < s -> 0 <= B (G s) <= W s.
Proof.
move=> sp.
have cg : continuous (G s : Y -> line).
  move=> y; exact (@continuous_comp Y X line j (@aer_gaussian R V x s n) y
    (@cj y) (@aer_gaussian_kernel_continuous R n x s _)).
have t := aer_contact_test cy cg.
apply/andP; split.
- exact (radon_value_nonnegative mt rt t (fun y => ltW (aer_gaussian_positive x n sp _))).
rewrite (@aer_contact_node_average R n Y j tau cy cj mt rt l lp x s sp).
have ck : continuous (fun y => K (x-j y,s)).
  move=> y; exact (@continuous_comp Y X line (fun z => x-j z) (fun u => K (u,s)) y
    (@continuousB R X Y (fun _ => x) j y (@cst_continuous Y X x y) (@cj y))
    (@aer_contact_gaussian_continuous R n l s lp sp _)).
apply: (monotone_daniell_integral_monotone (radon_value_daniell mt rt)
  t (aer_contact_test cy ck))=> y.
have eqn : G s y = @aer_gaussian R V 0 s n (x-j y).
  by rewrite /aer_gaussian aer_contact_difference_distance.
by rewrite eqn; exact (@aer_contact_kernel_lower R n l lp _ s sp).
Qed.

(** Source for [aer_near_hit_local_mass]: blueprint
    eq:ct:nearhit-scalar and eq:ct:nearhit-bank. The same
    comparison applies to the averages of the tilt and
    of the variation, since the cut-off is at most one. *)
Lemma aer_near_hit_local_mass (w : Y -> line) (s : R) :
  0 < s -> continuous w -> (forall y, 0 <= w y <= 1) ->
  B (fun y => w y * G s y) <= W s.
Proof.
move=> sp cw values.
have cg : continuous (G s : Y -> line).
  move=> y; exact (@continuous_comp Y X line j (@aer_gaussian R V x s n) y
    (@cj y) (@aer_gaussian_kernel_continuous R n x s _)).
have cf : continuous (fun y => (w y*G s y : line)).
  move=> y; exact (@continuousM R Y w _ y (cw y) (cg y)).
apply: (le_trans _ (andP (aer_near_hit_majorant sp)).2).
apply: (monotone_daniell_integral_monotone (radon_value_daniell mt rt)
  (aer_contact_test cy cf) (aer_contact_test cy cg))=> y.
exact (ler_piMl (ltW (aer_gaussian_positive x n sp _)) (andP (values y)).2).
Qed.
End NearHitMeasure.
