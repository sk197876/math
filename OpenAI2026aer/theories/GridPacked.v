(** OpenAI (2026), Lemma 6.3. The mass of the union over all grids. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  CoveringFamilyUP MetricClosedBalls FiniteCoverMeasureBounds
  TopologicalBorel BorelFamilyBasic BorelFunctionUP BorelFunctionBasic.
From OpenAI2026aer Require Import IntegralCauchy PackingForest PackingDensities GridVisit GridCapture GridAction GridEighth GridBudget.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridPacked.
Variable R : realType.

Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Variables (X : metricType R) (J : countType) (T : finType).
Variables (Q : T -> J -> set X) (d : T -> J -> R) (mu : set X -> \bar R).
Variables (B eps : R) (k : nat).
Local Notation cb := (@metric_closed_ball R X).
Local Notation w := (pow B (1/8)).
Local Notation W := (pow B (1/3)).
Local Notation L := (pow B eps).
Local Notation S := (E (W/2)).
Local Notation visit H := (@aer_grid_visit R X J T Q d mu L B H k).

(** Source for [aer_grid_spread]: blueprint eq:pk:packed-witnesses.
    The same density classes and the same terminal
    generation suffice for all the centres using the
    band from B to twice B. *)
Definition aer_grid_spread (D : set X) :=
  forall (x : X) (H C M R0 : R) (u a : nat -> R) (r : nat),
    0 <= M -> 0 < C -> C* H <= W -> pow B (1/2)/8 <= r%:R ->
    (forall i, (i < r)%N -> R0 <= M* E (u i)) ->
    (forall i j, (i < j)%N -> (j < r)%N ->
      [ /\ u i <= u j, W <= a j-a i &
        `|a j-a i| <= C* `|u j-u i| ]) ->
    (forall i, (i < r)%N -> exists t j, visit H x (M* E (u i)) (a i) t j) ->
    cb x R0 `<=` D.

(** Source for [aer_grid_packed]: blueprint pk:completion.
    Sum over the grids before assigning the threshold
    balls to the terminal cubes. The witness count
    thus pays for the whole family of grids. *)
Theorem aer_grid_packed (depth : J -> nat) (vol : set X -> \bar R) :
    is_measure mu -> (mu setT < +oo)%E ->
    (forall t i, borel_set (Q t i)) ->
    (forall t, aer_packing_forest (Q t) depth) ->
    (forall t, aer_packing_densities (Q t) setT (d t) mu vol) ->
    1 < B -> 0 < eps <= 1/80 -> 64 <= w -> 2* #|T|%:R <= w ->
    4*(k+8)%:R <= w ->
    exists D : set X, [ /\ borel_set D,
        (mu D <= (E (-w))%:E * mu setT)%E & aer_grid_spread D ].
Proof.
move=> mm fm borel forest dens b1 ee size grids high.
have [big _] := aer_grid_small_exponent b1 ee.
have [n [N [len jump gap span price]]] :=
  @aer_grid_budget R B eps k #|T| b1 ee size grids high.
exists (@aer_grid_terminal R X J T Q d mu L B S k n); split.
- exact: aer_grid_terminal_borel.
- apply: le_trans (@aer_grid_action R X J T Q d mu L B S k n
    depth vol (E 1) (E (W/4)) N mm fm forest dens big
    (real_exponential_positive laws _) (real_exponential_positive laws _)
    gap span) _.
  by apply: (lee_wpmul2r (measure_nonnegative mm setT)); rewrite lee_fin.
move=> x H C M R0 u a r mn cp wh many radii runs hits.
have count : (#|T|* n < r)%N by rewrite -(@ltr_nat R); exact (lt_le_trans len many).
have [t [i [selected inside]]] :=
  @aer_grid_capture R X J T Q d mu L B H k x S W C M R0 u a r n
    (lt_trans ltr01 big) (ltW (real_exponential_positive laws _))
    mn cp wh jump count radii runs hits.
by move=> y hy; exists t=> //; exists i=> //; exact: inside.
Qed.
End GridPacked.
