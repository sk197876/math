(** OpenAI (2026), Proposition 4.3. Contact and the price
    of the children. *)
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

From OpenAI2026aer Require Import SeparationChild SeparationPayment ContactActionAlgebra
  SeparationMesh.

Section SeparationSignedCells.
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

Local Notation cc := (@aer_child_constant R m L).
Variables (I : (Y -> R) -> R) (b : R) (f : X -> line) (e : R).
Local Notation S := (I (fun y => aer_local_gaussian x s f (j y))).
Local Notation V0 := (F nu (x,s)).
Local Notation cells p :=
  (forall z, mdist x z <= t*s -> forall w, aer_inward_signed_weight z l w ->
     I (fun y => w (j y)) <= p*budget z).

(** Source for [aer_separation_signed_cells]: blueprint
    eq:ct:child-contact-bound. The smaller price is needed
    only at the bottom. The sign at the first contact then
    forces a strict increase of the scale. *)
Theorem aer_separation_signed_cells (p q h U bottom : R) :
  0 < s -> 0 < l -> 1 <= t -> 1 <= L -> 0 < d -> L* l*(1+t) <= s ->
  0 < a -> continuous j -> is_measure tau -> (tau setT < +oo)%E ->
  (forall z, mdist x z <= t*s -> @aer_contact_room R m d z (L* l)) ->
  @aer_contact_finite_measure R V nu -> @aer_contact_action R Y setT I b ->
  continuous f -> (forall y, 0 <= f y <= 1) ->
  (forall y, mdist x y <= t*s -> f y = 1) ->
  0 < e -> 0 <= h -> a <= V0 -> h+e/2*V0 <= U -> `|U-S| <= e/4*a ->
  bottom <= s -> 0 <= p -> 0 <= q -> cc*q <= e/16 -> b*tail <= e/16*a ->
  cells p -> (bottom = s -> cells q) ->
  bottom < s /\ h <= cc* p*V0.
Proof.
move=> sp lp t1 large dp small ap cj mt ft room fn act cf fr on ep hn av sign
  gap low pn qn price edge child tiny.
have push := @aer_contact_action_push R Y setT I b act V j cj.
have paid u (un : 0 <= u) (all : cells u) : S <= cc*u*V0+e/16*a.
  have le := @aer_cell_child_estimate R m x s t l L d Y j tau a
    (fun w => I (fun y => w (j y))) f u b sp lp t1 large dp small ap mt ft
    room fn push cf fr on un all.
  exact (le_trans le (lerD (lexx _) edge)).
apply: (@aer_separation_payment R e a h V0 U S ep ap hn av sign gap
  bottom s cc p low (paid p pn child))=> eq.
exact (@aer_separation_small_payment R e a V0 S ap av cc q price (paid q qn (tiny eq))).
Qed.
End SeparationSignedCells.
