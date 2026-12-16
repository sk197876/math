(** OpenAI (2026), Proposition 4.3. The scalar estimate
    on a cell before summation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls StieltjesDistributionFunction.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  NonnegativeSumSupport.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar.

From Federer Require Import CoveringFamilyUP MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralUniqueness TopologicalBorel
  SummableRealFunctionUP SummableRealArithmetic MeasurePushforward
  MeasureRestriction MeasureScaleIntegral EuclideanLebesgueDimensions
  EuclideanBallVolume EuclideanClosedBallVolume CharacteristicFunctionUP
  CharacteristicFunctionSealed LatticeL1ApproximationLaws.
From OpenAI2026aer Require Import GaussianRadius ConfigurationSum InwardCover
  ContactRoom ContactBorelSource ContactTransfer ContactMeasure ContactIntegrals
  LocalisationBackground.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

From OpenAI2026aer Require Import ContactAction GaussianCutoff GaussianTail
  InwardSignedWeight SeparationCellSum SeparationActionCover.

From Federer Require Import RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP
  FunctionLatticeUP CompactSupportFunctionUP BorelFunctionUP BorelFunctionBasic.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import SeparationChild SeparationPayment ContactActionAlgebra
  ContactNodeMass ContactProbability ContactRadon ContactThreshold.

Section SeparationScalarWeight.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].

Variables (x : X) (s t l L d : R).
Local Notation line := (real_line_metric R).
Local Notation G := (@aer_gaussian R V x s m).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation K := ((4*(L+1))^+m).
Local Notation c := (E 1*(1+(4+8*K)+1)).
Local Notation vol := (@euclidean_unit_ball_volume R m).
Local Notation B y := (@metric_closed_ball R V y (L* l)).
Local Notation kernel := (@aer_contact_gaussian R m d).
Local Notation F := (@aer_contact_average R m kernel).
Local Notation tail := (@aer_gaussian_tail R m (t*s) s).
Variables (Y : metricType R) (j : Y -> X) (tau : set Y -> \bar R) (a : R).
Local Notation image := (measure_pushforward j tau).
Local Notation nu := (@aer_localisation_background R m d a Y j tau).
Local Notation budget := (fun z => fine (image (B z))+a* l^+m).

Hypotheses (cy : compact (@setT Y)) (cj : continuous j)
  (mt : is_measure tau) (rt : is_radon_measure tau).
Local Notation val := (@radon_value R Y).
Local Notation closed := (@metric_closed_ball R V).
Local Notation test := (@aer_inward_signed_weight R V).

(** Source for [aer_separation_scalar_weight]: blueprint
    eq:ct:nearhit-scalar. The signed test on a cell is
    nonnegative, at most one, and zero on the sphere. *)
Lemma aer_separation_scalar_weight (z : X) (w : X -> R) :
  0 < l -> test z l w ->
  ((val tau (fun y => w (j y)))%:E <= image (closed z l))%E.
Proof.
move=> lp wt.
have [kw _] := aer_inward_signed_compact lp wt.
have cont : continuous (fun y => (w (j y) : line)).
  move=> y; exact (@continuous_comp Y X line j w y (@cj y) (kw.1 _)).
have ft := aer_contact_test cy cont.
have meas : measure_measurable tau (j @^-1` (closed z l)).
  apply: (borel_regular_borel_measurable mt (radon_borel_regular mt rt)).
  exact (borel_function_preimage (continuous_borel_function cj)
    (closed_borel_set (@metric_closed_ball_closed R V z l))).
rewrite -[image _]mul1e.
apply: (@radon_value_le_measure R Y tau mt rt _ _ 1 ft meas ler01
  (fun y => (andP (aer_inward_signed_range wt _)).2))=> y out.
have le : l <= mdist z (j y) by rewrite leNgt; apply/negP=> h; apply: out; exact: ltW.
by rewrite (aer_inward_signed_zero wt le).
Qed.

(** Source for [aer_separation_scalar_budget]: blueprint
    eq:ct:nearhit-scalar. Only the energy on the enlarged
    cell remains. *)
Lemma aer_separation_scalar_budget (z : X) (w : X -> R) (C : R) (mu : set X -> \bar R) :
  @aer_contact_finite_measure R V mu -> 0 < l -> test z l w ->
  (image (closed z l) <= C%:E * mu (B z))%E ->
  val tau (fun y => w (j y)) <= C * fine (mu (B z)).
Proof.
move=> fm lp wt upper.
have le := le_trans (aer_separation_scalar_weight lp wt) upper.
by rewrite -lee_fin EFinM (@aer_contact_finite_value R V mu fm (B z)).
Qed.
End SeparationScalarWeight.
