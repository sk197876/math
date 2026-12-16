(** OpenAI (2026), Proposition 4.3. The next-generation
    estimate at a contact. *)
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

Section SeparationChild.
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

(** Source for [aer_child_constant]: blueprint
    eq:ct:child-contact-bound. This constant is independent
    of the index of the node, its radius and the contact. *)
Definition aer_child_constant := c*((1+vol^-1)*(K*E 1)).

(** Source for [aer_child_constant_positive]: blueprint
    eq:ct:child-contact-bound. *)
Lemma aer_child_constant_positive : 1 <= L -> 0 <= aer_child_constant.
Proof.
move=> large.
have kn := exprn_ge0 m (mulr_ge0 (ler0n R 4)
  (addr_ge0 (le_trans ler01 large) ler01)).
have vn := (@euclidean_unit_ball_volumeE R m).2.
have en := ltW (real_exponential_positive laws 1).
have cn : 0 <= 1+(4+8*K)+1 by lra.
have vp : 0 <= 1+vol^-1 by rewrite addr_ge0 ?ler01 ?invr_ge0 ?ltW.
exact (mulr_ge0 (mulr_ge0 en cn) (mulr_ge0 vp (mulr_ge0 kn en))).
Qed.

(** Source for [aer_cell_child_estimate]: blueprint
    eq:ct:cell-sum and eq:ct:child-contact-bound. The norm b
    includes the total mass of the node. The same estimate
    applies at the bottom with the cost for small nodes. *)
Theorem aer_cell_child_estimate (I : (X -> R) -> R) (f : X -> line) (p b : R) :
  0 < s -> 0 < l -> 1 <= t -> 1 <= L -> 0 < d -> L* l*(1+t) <= s ->
  0 < a -> is_measure tau -> (tau setT < +oo)%E ->
  (forall z, mdist x z <= t*s -> @aer_contact_room R m d z (L* l)) ->
  @aer_contact_finite_measure R V nu -> @aer_contact_action R V setT I b ->
  continuous f -> (forall y, 0 <= f y <= 1) ->
  (forall y, mdist x y <= t*s -> f y = 1) ->
  0 <= p -> (forall z, mdist x z <= t*s -> forall w, aer_inward_signed_weight z l w ->
     I w <= p*budget z) ->
  I (aer_local_gaussian x s f) <=
    aer_child_constant* p*F nu (x,s) + b*tail.
Proof.
move=> sp lp t1 large dp small ap mt ft room fn act cf fr on pn high.
have [k [z [centres count le]]] := @aer_cell_action_cover R m x s t l L sp lp t1
  large small I b act f p budget cf fr on high.
have bound := @aer_cell_sum R m x s t l L d k z sp lp t1 large dp small centres count
  Y j tau a ap mt ft (fun i => @room (z i) (centres i)) fn.
have cn := ltW (@aer_cell_prefactor_positive R m L large).
apply: (le_trans le); rewrite lerD2r.
apply: (le_trans (ler_wpM2l (mulr_ge0 pn cn) bound)).
by rewrite /aer_child_constant le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End SeparationChild.
