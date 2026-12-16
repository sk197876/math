(** OpenAI (2026), Lemma 6.2. Dilation from a witness on the path. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP
  CoveringFamilyLaws EuclideanMetricSeparability MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralComparison PartialExtendedOrderLoci
  MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP SummableRealArithmetic
  StieltjesDistributionFunction RealTotalCharacteristicBounds TopologicalBorel
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureCharacteristicIntegral
  RealMetricBackground MetricProductBackground MetricSubsetBackground
  InnerNormedTopology RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP RealPowerNaturalHausdorff RealPowerExponentOrder RealPowerSuccessor.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian ContactHeatKernel ContactRoom
  ContactBorelSource ContactTransfer ContactMeasure ChargeKernel ChargeRadius
  ChargeTests ChargePeriodic ChargePeriodised ContactWeight ChargeMass FluxWindowMass ExcessRun ExcessScalarUse FluxTiltPrice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxRun.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation U := (@metric_open_ball R X).
Local Notation measure := (set X -> \bar R).
Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation P := (pow (2* pi) (-(m%:R/2))).
Local Notation V := [the metricType R of X].
Local Notation beta := (P* E (-(9/2))).
Local Notation finite := (@aer_contact_finite_measure R V).
Local Notation K := (@aer_contact_gaussian R m).
Local Notation avg l := (@aer_contact_average R m (K l)).


Local Notation line := (real_line_metric R).
Variables (nu : measure) (x : X).
Local Notation period := (16*1:R).
Local Notation G := (fun s => avg period nu (x,s)).
Local Notation W := (fun t => E t^+2* G (E t)).
Variables (a b T a0 K0 F L0 e : R) (A I : line -> line).
Hypothesis run : @aer_excess_run R a b T a0 K0 F L0 A W e I.
Local Notation level := (fun t => 2* t-Lg (I t)).

(** Source for [aer_flux_run_dilation]: blueprint eq:pk:cube-range.
    The future bound on the Gaussian envelope applies
    up to a dilation by T. *)
Lemma aer_flux_run_dilation (t u : R) :
    0 < T -> Lg T <= F -> a <= t <= e -> 1 <= u <= T ->
    u* E t <= E b /\ G (u* E t) <= L0* pow u (K0-2)* E (- level t).
Proof.
move=> tp logT it /andP[one size].
have room := ltW (@aer_flux_scale_room R u t b F T tp logT
  (aer_excess_run_room run it) size).
split=> //.
exact (@aer_excess_dilation R T G a b K0 F L0 a0 e A I run t u it one room).
Qed.

(** Source for [aer_flux_run_bounds]: blueprint eq:pk:cube-range
    and eq:pk:flux-weight. The dilation u controls the mass
    on the comparison ball. A single doubling controls the
    weighted integral of the tilt. *)
Theorem aer_flux_run_bounds (t u L v : R) (n : nat) :
    finite nu -> 0 < T -> Lg T <= F -> 0 < L0 -> E b <= 1 ->
    a <= t <= e -> 2 <= u <= T -> K0-2+m%:R <= n%:R ->
    L0/beta* u^+n <= L -> v <= G (2* E t) ->
    [ /\ u* E t <= 1, (nu (B x (u* E t)) <= (L* E (- level t)* E t^+m)%:E)%E &
      v <= L0* pow 2 (K0-2)* E (- level t) ].
Proof.
move=> fn tp logT lp roof it /andP[two up] deg cost tilt.
have one := le_trans (ler1n R 2) two.
have [room cap] := aer_flux_run_dilation tp logT it (introT andP (conj one up)).
have sp := real_exponential_positive laws t.
have pp : 0 < period by rewrite mulr1 ltr0n.
have wide := @aer_flux_window_mass R m nu x period (E t) u L0 (level t) L K0
  n fn pp sp one lp deg cost cap.
have un := ltW (mulr_gt0 (lt_le_trans ltr01 one) sp).
have sub : B x (u* E t) `<=` B x (3*(u* E t)).
  by move=> y hy; exact (le_trans hy (ler_peMl un (ler1n R 3))).
have short := aer_flux_run_dilation tp logT it
  (introT andP (conj (ler1n R 2) (le_trans two up))).
split; [exact (le_trans room roof) |
  exact (le_trans (measure_mono (aer_contact_is_measure fn) sub) wide) |
  exact (le_trans tilt short.2)].
Qed.
End FluxRun.
