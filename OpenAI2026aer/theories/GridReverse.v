(** OpenAI (2026), Lemma 6.3. The cube associated with a witness. *)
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
From OpenAI2026aer Require Import IntegralCauchy GridScale GridForest GridShifts GridBorel GridVolume GridDensity GridPacked ContactBorelSource GridVisit GridCover GridDiameter FluxControlled.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridReverse.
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
Variables (B eps : R) (k : nat) (x : X).
Local Notation L := (pow B eps).
Local Notation H := (m%:R*40:R).
Local Notation controlled t := (@aer_flux_controlled X J (Q t) R setT (d t) mu).
Local Notation visit := (@aer_grid_visit R X J G Q d mu L B H k x).

(** Source for [aer_grid_reverse]: blueprint eq:pk:cube-range
    and eq:pk:reverse-fraction. In the proof it suffices to
    test cubes containing the closed ball of radius r.
    The adjacent grid gives a cube containing twice this ball. *)
Definition aer_grid_reverse (r a : R) :=
  40* r < 1 /\
  forall t (j : J), 16* r < side j.1 <= 40* r ->
    cb x r `<=` Q t j -> Q t j `<=` cb x (H* r) ->
    controlled t j (E (-a)) (L^+k* E (-a)) L.

(** Source for [aer_grid_witness_cube]: blueprint pk:reverse.
    The same value of H applies in all the adjacent grids. *)
Theorem aer_grid_witness_cube (r a : R) :
    0 < r -> B+1 < a < 2* B-1 ->
    aer_grid_reverse r a -> exists t j, visit r a t j.
Proof.
move=> rp /andP[lo hi] [small test].
have [t [j [sz wide _]]] := @aer_grid_cover R m x r rp small.
have sub : cb x r `<=` Q t j.
  move=> y hy; apply: wide.
  by rewrite /metric_closed_ball /= in hy *; lra.
have mem : cb x r x by rewrite /metric_closed_ball /= mdistxx; exact: ltW.
have cap : Q t j `<=` cb x (H* r).
  rewrite -mulrA; exact (@aer_grid_in_ball R m (shift t) j x r (sub _ mem) (andP sz).2).
exists t,j; split=> //.
- by apply/andP; split; lra.
exact (test t j sz sub cap).
Qed.
End GridReverse.
