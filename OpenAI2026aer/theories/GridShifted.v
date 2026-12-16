(** OpenAI (2026), Lemma 6.3. The estimate for the adjacent grids. *)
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
From OpenAI2026aer Require Import IntegralCauchy GridScale GridForest GridShifts GridBorel GridVolume GridDensity GridPacked ContactBorelSource.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridShifted.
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

(** Source for [aer_grid_shifted]: blueprint eq:pk:packed-witnesses.
    All scales below one use the same family of shifts.
    No truncation of the measure to any cube is needed. *)
Theorem aer_grid_shifted (B eps : R) (k : nat) :
    finite mu -> 1 < B -> 0 < eps <= 1/80 ->
    let w := pow B (1/8) in
    64 <= w -> 2* #|G|%:R <= w -> 4*(k+8)%:R <= w ->
    exists D : set X, [ /\ borel_set D,
        (mu D <= (E (-w))%:E * mu setT)%E & spread B eps k D ].
Proof.
move=> [mm bm fm] b1 ee w size grids high.
apply: (@aer_grid_packed R X J G Q d mu B eps k fst vol mm fm
  (fun t i => @aer_grid_borel R m (shift t) i)
  (fun t => @aer_grid_forest R m (shift t)) _ b1 ee size grids high).
by move=> t; exact (@aer_grid_densities R m mu mm bm fm (shift t)).
Qed.
End GridShifted.
