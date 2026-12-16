(** OpenAI (2026), Lemma 6.3. The union over all bands. *)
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
From OpenAI2026aer Require Import IntegralCauchy GridScale GridForest GridShifts GridBorel GridVolume GridDensity GridPacked ContactBorelSource GridShifted.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridBands.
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

(** Source for [aer_grid_enlarge]: blueprint pk:completion.
    A union of terminal regions retains every threshold
    ball belonging to one of them. *)
Lemma aer_grid_enlarge (D A : set X) (B eps : R) (k : nat) :
    D `<=` A -> spread B eps k D -> spread B eps k A.
Proof.
move=> sub all x H C M R0 u a r mn cp room n first pair cubes.
exact: subset_trans (all x H C M R0 u a r mn cp room n first pair cubes) sub.
Qed.

(** Source for [aer_grid_bands]: blueprint eq:pk:all-contact-bound.
    Take the union before charging. A centre with several
    derivative times therefore enters the estimate only
    once, even if different times give different bands. *)
Theorem aer_grid_bands (q k : nat) (B : 'I_q -> R) (eps w : R) :
    finite mu -> 0 < eps <= 1/80 ->
    (forall i, 1 < B i) -> (forall i, w <= pow (B i) (1/8)) ->
    64 <= w -> 2* #|G|%:R <= w -> 4*(k+8)%:R <= w ->
    exists D : set X, [ /\ borel_set D,
        (mu D <= (q%:R* E (-w))%:E * mu setT)%E &
        forall i, spread (B i) eps k D ].
Proof.
move=> finite_mu ee large low size grids high.
have [mm _ fm] := finite_mu.
have [A law] := choice (fun i =>
  @aer_grid_shifted R m mu (B i) eps k finite_mu (large i) ee
    (le_trans size (low i)) (le_trans grids (low i)) (le_trans high (low i))).
pose D := \bigcup_(i in setT) A i.
have sub i : A i `<=` D by move=> z zi; exists i.
exists D; split.
- apply: borel_set_countable_union; first exact: countableP.
  by move=> i _; have [b _ _] := law i.
- have fin : mu setT \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative mm setT)).
  have bound := @measure_finite_indexed_cover R X [the finType of 'I_q] mu mm D A
    (ltac:(by move=> y)).
  have cmp : (\sum_i mu (A i) <= \sum_(i : 'I_q) (E (-w)* fine (mu setT))%:E)%E.
    apply: lee_sum=> i _; have [_ mass _] := law i.
    apply: le_trans mass _; rewrite EFinM (fineK fin).
    apply: (lee_wpmul2r (measure_nonnegative mm setT)).
    by rewrite lee_fin real_exponential_order lerN2 low.
  rewrite sumEFin sumr_const card_ord -mulr_natl mulrA EFinM (fineK fin) in cmp.
  exact (le_trans bound cmp).
move=> i; have [_ _ take] := law i.
exact: aer_grid_enlarge (sub i) take.
Qed.
End GridBands.
