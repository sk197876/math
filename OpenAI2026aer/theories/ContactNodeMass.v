(** OpenAI (2026), proof of Proposition 4.3.
    The mass and Gaussian averages of the two node measures. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section NodeMass.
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

(** Source for [aer_contact_node_mass]: blueprint eq:ct:stopping-q.
    The mass used for the tests is the whole mass of the
    positive measure on the compact set of representatives. *)
Lemma aer_contact_node_mass : image setT = tau setT.
Proof. by rewrite /image /measure_pushforward preimage_setT. Qed.

(** Source for [aer_contact_node_finite]: blueprint eq:ct:stopping-q.
    The test measure on the covering space is finite and
    its Borel sets are measurable. *)
Lemma aer_contact_node_finite : @aer_contact_finite_measure R V image.
Proof.
constructor; first exact (@measure_pushforward_is_measure R Y X j tau mt).
- move=> A ba; apply: pushforward_measurable_from_preimage.
  exact (@borel_regular_borel_measurable R Y tau mt (radon_borel_regular mt rt)
    _ (@borel_function_preimage Y X j (@continuous_borel_function Y X j cj) A ba)).
rewrite aer_contact_node_mass; exact (radon_compact_finite rt cy).
Qed.

Variables l d : R.
Local Notation G := (@aer_contact_gaussian R n l).
Local Notation F := (@aer_contact_average R n G).
Local Notation nu := (@aer_localisation_background R n l d Y j tau).
Hypothesis lp : 0 < l.

(** Source for [aer_contact_background_budget]: blueprint eq:ct:node-conclusion.
    The cell has side length k times the node radius. Its
    volume contributes the fixed factor k to the power n. *)
Theorem aer_contact_background_budget (k r : R) :
    0 <= d -> 0 <= k -> 0 <= r -> l = k*r ->
    fine (nu setT) <= (1+k^+n) * (fine (image setT)+d*r^+n).
Proof.
move=> dp kp rp size.
have small := radon_compact_finite rt cy.
have one := @constant_integral R Y tau mt small 1.
rewrite mul1r in one.
rewrite (@aer_background_mass R n l d Y j tau lp cy mt rt)
  (radon_valueP one) aer_contact_node_mass /= size exprMn.
pose a := fine (tau setT).
have pos : 0 <= a := fine_ge0 (measure_nonnegative mt setT).
have eq : (1+k^+n)*(a+d*r^+n) =
    a+d*(k^+n*r^+n) + (k^+n*a+d*r^+n) by ring.
rewrite -/a eq lerDl.
exact (addr_ge0 (mulr_ge0 (exprn_ge0 n kp) pos)
  (mulr_ge0 dp (exprn_ge0 n rp))).
Qed.

(** Source for [aer_contact_node_average]: blueprint eq:ct:stopping-q.
    The same contact average can be evaluated on the
    compact representatives or on the ambient image. *)
Lemma aer_contact_node_average x s : 0 < s ->
    F image (x,s) = radon_value tau (fun z => G (x-j z,s)).
Proof.
move=> sp.
pose f (z : X) := G (x-z,s).
have cf : continuous f.
  have cv := @aer_contact_gaussian_continuous R n l s lp sp.
  move=> z; exact (@continuous_comp X X line (fun y => x-y) (fun y => G (y,s)) z
    (@continuousB R X X (fun _ => x) id z (@cst_continuous X X x z)
      (@cvg_id X (nbhs z))) (cv _)).
have ft : continuous (fun y => f (j y)).
  move=> z; exact (@continuous_comp Y X line j f z (@cj z) (cf _)).
have int := radon_value_integral mt rt (aer_contact_test cy ft).
have im := (@real_total_pushforward_integral_iff R Y X tau mt j f int.1 _).1 int.
exact (radon_valueP im).
Qed.

(** Source for [aer_contact_background_identity]: blueprint eq:ct:cell-sum.
    The constant density contributes exactly d to each
    Gaussian average of the background measure. *)
Theorem aer_contact_background_identity x s :
    0 < d -> 0 < s -> F nu (x,s) = F image (x,s) + d.
Proof.
move=> dp sp.
rewrite (@aer_contact_node_average x s sp).
exact (@aer_background_average R n l d Y j tau lp dp cy cj mt rt x s sp).
Qed.
End NodeMass.
