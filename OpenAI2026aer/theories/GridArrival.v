(** OpenAI (2026), Section 6. A contact avoiding all the terminal sets. *)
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
  GeometricPowerBounds EuclideanLebesgueDimensions BorelRegularMeasureUP
  InnerNorm InnerNormInequalities CoveringFamilyLaws MetricProductBackground
  MetricSubsetBackground InnerNormedTopology CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP.
From OpenAI2026aer Require Import IntegralCauchy GridScale GridForest GridShifts GridBorel GridVolume GridDensity GridPacked ContactBorelSource GridShifted GridBands GridPrice GridPayment
  ContactCell ContactGaussian ContactHeatKernel ContactRoom ContactTransfer ContactMeasure ChargeRadius ContactWeight GridContradiction ExcessLocal GridHits GridSpacing SignedExcessRates BandChoice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridArrival.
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
Local Notation l := (16*1:R).
Local Notation A := (@aer_charge_radius R m 2 1).
Local Notation z0 := (@aer_contact_midpoint R m l).
Local Notation cube := (@aer_contact_cube R m l).
Local Notation K := (@aer_contact_gaussian R m l).
Local Notation avg := (@aer_contact_average R m K).
Local Notation price := (@aer_grid_charge R m).
Variables (q k : nat) (B : nat -> R) (eps T c0 h1 : R).
Variables (h : set X -> \bar R) (Z : set X) (c rho d0 : R).
Local Notation F := (@aer_signed_rate R q.+1 T).
Local Notation theta := (E (-(F^+2))).
Local Notation w := (2* F^+3).
Variables (f : X -> real_line_metric R) (U : X -> R -> R) (nu : set X -> \bar R).
Local Notation contact := (@aer_excess_contact R m l mu theta rho f U (E (-(2* F))) nu).


(** Source for [aer_grid_arrival]: blueprint pk:completion
    and eq:pk:all-contact-bound. Choose a contact before
    following its path. No band in the prescribed family
    can satisfy all the required density estimates there. *)
Theorem aer_grid_arrival :
    (0 < m)%N -> finite h -> finite mu -> mu (~` cube) = 0%E ->
    0 < c -> 0 < d0 -> A* rho <= 1 ->
    (mu setT <= d0%:E)%E -> ((E (-(2* F))* d0)%:E <= h Z)%E ->
    0 < eps <= 1/80 -> 2 <= F -> price c* q.+1%:R <= F ->
    64 <= w -> 2* #|G|%:R <= w -> 4*(k+8)%:R <= w ->
    aer_band_spacing q T c0 h1 B ->
    (forall x, Z x -> exists s v,
      [ /\ contact x s v, mdist z0 x <= 1, avg h (x,s) <= c* theta &
        forall t, s <= t <= 2* rho -> avg mu (x,t) <= theta ]) ->
    exists (x : X) (s v : R) (D : set X),
      [ /\ contact x s v, mdist z0 x <= 1,
        forall t, s <= t <= 2* rho -> avg mu (x,t) <= theta,
        forall i, (i <= q)%N -> spread (B i) eps k D & ~ cb x (A* v) `<=` D ].
Proof.
move=> mp fh fn null cp dp short small catch ee f2 cost size grids high levels hits.
have zero : @RealExponential.logarithm R 1 <= F^+2.
  by rewrite (real_logarithm_one R) sqr_ge0.
have bands := @aer_grid_spacing R q T c0 h1 F 1 B f2 (lexx _) zero levels.
pose B1 := fun i : 'I_q.+1 => B (val i).
have large (i : 'I_q.+1) : 1 < B1 i by have [big _ _ _ _] := bands _ (ltn_ord i).
have low (i : 'I_q.+1) : w <= pow (B1 i) (1/8) by have [_ big _ _ _] := bands _ (ltn_ord i).
have [x [s [v [D [hit near cap all out]]]]] :=
  @aer_grid_hits R m mu q.+1 k B1 eps h Z F c rho d0 f U nu mp fh fn null cp
    dp short small catch ee f2 cost large low size grids high hits.
exists x,s,v,D; split=> // i iq.
exact (all (@Ordinal q.+1 i iq)).
Qed.
End GridArrival.
