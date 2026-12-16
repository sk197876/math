(** OpenAI (2026), Lemma 5.2.
    The local Gaussian comparison on a compact source. *)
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

From Federer Require Import SubgraphRadonMeasureSum MeasureBinaryAddition RadonMeasureUP RadonWeightedPushforwardIntegral
  FunctionLatticeUP CompactSupportFunctionUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import GaussianProbes SeparationChild SeparationPayment ContactActionAlgebra
  SeparationScalar ContactNodeMass ContactProbability ContactRadon ContactDomination.

From OpenAI2026aer Require Import SeparationScalarCells SeparationScalarWeight.

From OpenAI2026aer Require Import ExcessCells.
Section ExcessCellImage.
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
Local Notation G2 := (@aer_gaussian R V x (2*s) m).
Local Notation tail := ((5*2^+m)*E (-(t^+2/8))).
Variables (Y : metricType R) (j : Y -> X) (tau : set Y -> \bar R) (a : R).
Local Notation image := (measure_pushforward j tau).
Local Notation nu := (@aer_localisation_background R m d a Y j tau).
Local Notation budget := (fun z => fine (image (B z))+a* l^+m).

Variables (P Q : set Y -> \bar R).
Hypotheses (cy : compact (@setT Y)) (cj : continuous j)
  (mt : is_measure tau) (rt : is_radon_measure tau)
  (mp : is_measure P) (rp : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q).
Local Notation val := (@radon_value R Y).
Local Notation energy := (fun S : set Y => (P S + Q S)%E).
Local Notation en := (measure_pushforward j energy).
Local Notation M := (val tau (fun _ => 1)).
Local Notation test := (@aer_inward_signed_weight R V).

Local Notation closed := (@metric_closed_ball R V).

(** Source for [aer_excess_cell_image]: blueprint
    eq:ex:maximiser-bounds. The cell test is bounded by the
    mass of the closed ball, and the sum of the energies
    is measured on its enlargement. *)
Theorem aer_excess_cell_image (f : X -> line) (C : R) :
  let W := aer_local_gaussian x s f in
  let g := fun y => W (j y) in
  0 < s -> 0 < l -> 1 <= t -> 1 <= L -> L* l*(1+t) <= s ->
  continuous f -> (forall y, 0 <= f y <= 1) ->
  (forall y, mdist x y <= t*s+s -> f y = 1) ->
  0 <= C ->
  (forall z, mdist x z <= t*s ->
    (image (closed z l) <= C%:E * en (B z))%E) ->
  val tau g <= C*E 1*(K*E 1)*(val P g+val Q g)+
    tail*val tau (fun z => G2 (j z)).
Proof.
move=> W g sp lp t1 large small cf fr on cn cells.
have me := measure_binary_addition_is_measure mp mq.
have re := radon_measure_binary_addition mp mq rp rq.
have finite := @aer_contact_node_finite R m Y j energy cy cj me re.
have cw : continuous (W : X -> line).
  move=> y; exact (@continuousM R X f G y (cf y)
    (@aer_gaussian_kernel_continuous R m x s y)).
have cg : continuous (g : Y -> line).
  move=> y; exact (@continuous_comp Y X line j W y (@cj y) (cw _)).
have pg y : 0 <= g y := mulr_ge0 (andP (fr _)).1 (ltW (aer_gaussian_positive x m sp _)).
have kg := aer_contact_test cy cg.
have eqn := @aer_contact_test_sum R Y P Q mp rp mq rq g (conj kg pg).
have ea := radon_value_integral me re kg.
have iw := (@real_total_pushforward_integral_iff R Y X energy me j W ea.1 _).1 ea.
have ft := @aer_contact_node_finite R m Y j tau cy cj mt rt.
have it := radon_value_integral mt rt kg.
have iu := (@real_total_pushforward_integral_iff R Y X tau mt j W it.1 _).1 it.
have ct : continuous (fun z : Y => (G2 (j z) : line)).
  move=> z; exact (@continuous_comp Y X line j G2 z (@cj z)
    (@aer_gaussian_kernel_continuous R m x (2*s) _)).
have q2 := radon_value_integral mt rt (aer_contact_test cy ct).
have ig := (@real_total_pushforward_integral_iff R Y X tau mt j G2 q2.1 _).1 q2.
rewrite -eqn.
exact (@aer_excess_cell_estimate R m x s t l L sp lp t1 large small f fr on
  image en _ _ _ C ft finite iu iw ig cn cells).
Qed.
End ExcessCellImage.
