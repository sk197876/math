(** OpenAI (2026), Lemma 6.3. The estimate of all contacts. *)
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
  ContactCell ContactGaussian ContactHeatKernel ContactRoom ContactTransfer ContactMeasure ChargeRadius ContactWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridContradiction.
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
Variables (q k : nat) (B : 'I_q -> R) (eps : R).
Variables (h : set X -> \bar R) (Z : set X) (F c rho d0 : R).
Local Notation theta := (E (-(F^+2))).
Local Notation w := (2* F^+3).

(** Source for [aer_grid_contradiction]: blueprint
    eq:pk:all-contact-bound. All admissible scales are
    taken for the projected measures. The estimate
    applies to the whole set Z and thus also to any
    family of contacts whose projection lies in Z. *)
Theorem aer_grid_contradiction :
    (0 < m)%N -> finite h -> finite mu -> mu (~` cube) = 0%E ->
    0 < c -> 0 < d0 -> A* rho <= 1 ->
    (mu setT <= d0%:E)%E -> ((E (-(2* F))* d0)%:E <= h Z)%E ->
    0 < eps <= 1/80 -> 2 <= F -> price c* q%:R <= F ->
    (forall i, 1 < B i) -> (forall i, w <= pow (B i) (1/8)) ->
    64 <= w -> 2* #|G|%:R <= w -> 4*(k+8)%:R <= w ->
    (forall x, Z x -> mdist z0 x <= 1) ->
    (forall x, Z x -> exists u v,
      [ /\ 0 < u <= v, v <= rho, theta <= avg mu (x,v),
        avg mu (x,2* v) <= theta /\ avg h (x,u) <= c* theta &
        forall D, (forall i, spread (B i) eps k D) -> cb x (A* v) `<=` D ]) ->
    False.
Proof.
move=> mp fh fn null cp dp short small catch ee f2 cost large low
  size grids high mid hit.
have [D [_ mass all]] := @aer_grid_bands R m mu q k B eps w
  fn ee large low size grids high.
have pay : (h Z <= (price c)%:E * mu D)%E.
  apply: (@aer_grid_payment R m h mu Z D c theta rho mp fh fn null cp
    (real_exponential_positive laws _) short mid).
  move=> x zx.
  have [u [v [uv cap lo rest take]]] := hit _ zx.
  by exists u,v; split=> //; exact (take D all).
have pc : (0 <= (price c)%:E)%E by rewrite lee_fin; exact (ltW (@aer_grid_charge_positive R m c cp)).
have pq : (0 <= (q%:R* E (-w))%:E)%E.
  by rewrite lee_fin; exact (mulr_ge0 (ler0n R q) (ltW (real_exponential_positive laws _))).
have upper := le_trans catch (le_trans pay (lee_wpmul2l pc
  (le_trans mass (lee_wpmul2l pq small)))).
by rewrite -!EFinM lee_fin leNgt (aer_grid_price dp f2 cost (lexx w)) in upper.
Qed.
End GridContradiction.
