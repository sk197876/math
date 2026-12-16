(** OpenAI (2026), Lemma 6.3. A threshold ball outside the terminal region. *)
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
  ContactCell ContactGaussian ContactHeatKernel ContactRoom ContactTransfer ContactMeasure ChargeRadius ContactWeight GridContradiction ExcessLocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridHits.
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
Variables (f : X -> real_line_metric R) (U : X -> R -> R) (nu : set X -> \bar R).
Local Notation contact := (@aer_excess_contact R m l mu theta rho f U (E (-(2* F))) nu).

(** Source for [aer_grid_hits]: blueprint pk:completion and
    eq:pk:all-contact-bound. If the set of contacts has the
    prescribed mass, at one of them the enlarged threshold
    ball escapes a region containing all balls obtained from the witnesses. *)
Theorem aer_grid_hits :
    (0 < m)%N -> finite h -> finite mu -> mu (~` cube) = 0%E ->
    0 < c -> 0 < d0 -> A* rho <= 1 ->
    (mu setT <= d0%:E)%E -> ((E (-(2* F))* d0)%:E <= h Z)%E ->
    0 < eps <= 1/80 -> 2 <= F -> price c* q%:R <= F ->
    (forall i, 1 < B i) -> (forall i, w <= pow (B i) (1/8)) ->
    64 <= w -> 2* #|G|%:R <= w -> 4*(k+8)%:R <= w ->
    (forall x, Z x -> exists s v,
      [ /\ contact x s v, mdist z0 x <= 1, avg h (x,s) <= c* theta &
        forall t, s <= t <= 2* rho -> avg mu (x,t) <= theta ]) ->
    exists (x : X) (s v : R) (D : set X),
      [ /\ contact x s v, mdist z0 x <= 1,
        forall t, s <= t <= 2* rho -> avg mu (x,t) <= theta,
        forall i, spread (B i) eps k D & ~ cb x (A* v) `<=` D ].
Proof.
move=> mp fh fn null cp dp short small catch ee f2 cost large low
  size grids high hits.
apply: contrapT=> taken.
apply: (@aer_grid_contradiction R m mu q k B eps h Z F c rho d0 mp fh fn
  null cp dp short small catch ee f2 cost large low size grids high).
- by move=> x zx; have [s [v [_ mid _ _]]] := hits _ zx.
move=> x zx; have [s [v [hit mid payment cap]]] := hits _ zx.
have [_ [sp [/andP[sv vr] [_ [value _]]]]] := hit.
exists s,v; split=> //.
- by rewrite sp sv.
- exact: ltW.
- by rewrite value.
- split=> //; apply: cap; apply/andP; split.
  + exact (le_trans sv (ler_peMl (le_trans (ltW sp) sv) (ler1n R 2))).
  exact (ler_wpM2l (ler0n R 2) (ltW vr)).
move=> D all; apply: contrapT=> out.
by apply: taken; exists x,s,v,D.
Qed.
End GridHits.
