(** OpenAI (2026), Lemma 6.3. Packing the witnesses. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  CoveringFamilyUP MetricClosedBalls FiniteCoverMeasureBounds
  TopologicalBorel BorelFamilyBasic BorelFunctionUP BorelFunctionBasic
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanCoordinateMetric RealMetricBackground DyadicScaleBounds
  GeometricPowerBounds EuclideanLebesgueDimensions BorelRegularMeasureUP.
From OpenAI2026aer Require Import IntegralCauchy GridScale GridForest GridShifts GridBorel GridVolume GridDensity GridPacked ContactBorelSource GridVisit GridCover GridDiameter FluxControlled GridReverse GridPath ChargeRadius ExcessPath Witnesses.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridRoute.
Variable R : realType.

Variable m : nat.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation label := ({ffun 'I_m -> int}).
Local Notation J := [the countType of (nat * label)%type].
Local Notation G := [the finType of {ffun 'I_m -> 'I_3}].
Local Notation cb := (@metric_closed_ball R X).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation shift := (@aer_grid_shift m).
Local Notation Q := (fun t => @aer_grid_cube R m (shift t)).
Local Notation side := (@aer_grid_side R).
Variable mu : set X -> \bar R.
Local Notation d := (fun t => @aer_grid_density R m mu (shift t)).
Local Notation finite := (@aer_contact_finite_measure R X).
Local Notation spread := (@aer_grid_spread R X J G Q d mu).
Local Notation H := (m%:R*40:R).
Local Notation A := (@aer_charge_radius R m 2 1).

(** Source for [aer_grid_route]: blueprint pk:completion and
    eq:pk:all-contact-bound. Choose the lower threshold for
    Lemma 6.1 before fixing a band. At each witness use
    Lemma 6.2 on the shifted cube. Then the terminal
    region covers the required multiple of the first ball. *)
Theorem aer_grid_route (C0 c0 theta e : R) :
    1 <= C0 -> 0 < c0 -> 0 < theta -> 0 < e ->
    exists b : R, 4096 <= b /\
    forall (multi : bool) (P : nat) (t0 tb te a0 B K C Q0 : R)
      (a I U Z dU dZ D Y J0 : R -> R)
      (eps M : R) (k : nat) (x : X),
    (2 <= P)%N -> 16 <= a0 -> b <= B -> 4 <= K -> 20* C0 <= Q0 ->
    1 <= M -> 0 < C -> C* H <= pow B (1/3) -> C* A <= B/2 -> a t0 <= B/2 ->
    @aer_excess_path R multi P t0 tb te a0 B K C C0 c0 Q0 a I U Z dU dZ D Y J0 ->
    (forall t, tb <= t <= te -> B+1 < a t < 2* B-1 ->
      (if multi then (10* C0)^-1 else pow B (-e))* I t <= D t ->
      (multi -> J0 t <= theta* I t) ->
      @aer_grid_reverse R m mu B eps k x (M* E t) (a t)) ->
    forall S, spread B eps k S -> cb x (A* E t0) `<=` S.
Proof.
move=> c1 cp tp ep.
have [b [size witness]] := @aer_lemma_6_1 R C0 c0 theta e c1 cp tp ep.
exists b; split=> // multi P t0 tb te a0 B K C Q0 a I U Z dU dZ D Y J0
  eps M k x p2 base large k4 price wide lip room gap start path rev S take.
have hit := witness multi P t0 tb te a0 B K C Q0 a I U Z dU dZ D Y J0
  p2 base large k4 price path.
apply: (@aer_grid_path R X J G Q d mu B eps k S x H C M A multi t0 tb te
  C0 theta e a I D J0 take wide lip room gap (andP (aer_excess_times path)).1
  start (aer_excess_movement path) hit).
move=> t band level tilt transition.
exact (@aer_grid_witness_cube R m mu B eps k x (M* E t) (a t)
  (mulr_gt0 (lt_le_trans ltr01 wide) (real_exponential_positive laws _))
  level (rev _ band level tilt transition)).
Qed.
End GridRoute.
