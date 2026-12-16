(** OpenAI (2026), Section 6. The two inequalities at a witness. *)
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
From OpenAI2026aer Require Import IntegralCauchy GridScale GridForest GridShifts GridBorel GridVolume GridDensity GridPacked ContactBorelSource GridVisit GridCover GridDiameter FluxControlled GridReverse GridPath ChargeRadius ExcessPath Witnesses GridRoute FluxWindow FluxWindowRange GridStrength GridCapacity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridStrongRoute.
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
Local Notation d mu := (fun t => @aer_grid_density R m mu (shift t)).
Local Notation finite := (@aer_contact_finite_measure R X).
Local Notation spread mu := (@aer_grid_spread R X J G Q (d mu) mu).
Local Notation H := (m%:R*40:R).
Local Notation A := (@aer_charge_radius R m 2 1).

Variables (C0 c0 C eps : R).
Local Notation theta := ((100* C0)^-1).
Local Notation e := (eps/2).
Local Notation L B := (pow B eps).
Local Notation M B := (@aer_flux_window R (L B)).

(** Source for [aer_grid_strong_route]: blueprint pk:completion,
    eq:pk:flux-lower and eq:pk:all-contact-bound. Choose
    the lower threshold uniformly in both measures.
    The two inequalities needed for the mixed term hold
    at every selected witness. *)
Theorem aer_grid_strong_route :
    1 <= C0 -> 0 < c0 -> 0 < C -> 0 < eps <= 1 ->
    exists b, 1 < b /\
    forall (multi : bool) (P : nat) (t0 tb te a0 B K C1 Q0 : R)
      (a I U Z dU dZ D Y J0 : R -> R)
      (k : nat) (x : X) (mu : set X -> \bar R),
    (2 <= P)%N -> 16 <= a0 -> b <= B -> 4 <= K -> 20* C0 <= Q0 ->
    C1 <= C -> a t0 <= B/2 ->
    @aer_excess_path R multi P t0 tb te a0 B K C1 C0 c0 Q0 a I U Z dU dZ D Y J0 ->
    (multi = false -> forall t, tb <= t <= te -> J0 t = 0) ->
    (forall t, tb <= t <= te -> B+1 < a t < 2* B-1 ->
      3*(I t/L B) <= D t -> 10* J0 t <= D t ->
      @aer_grid_reverse R m mu B eps k x (M B* E t) (a t)) ->
    forall S, spread mu B eps k S -> cb x (A* E t0) `<=` S.
Proof.
move=> c1 cp pos ep.
have tp : 0 < theta by rewrite invr_gt0 mulr_gt0 ?ltr0n //; exact (lt_le_trans ltr01 c1).
have e0 := divr_gt0 (andP ep).1 (ltr0n R 2).
have [b [size witness]] := @aer_lemma_6_1 R C0 c0 theta e c1 cp tp e0.
have [r [r1 cap]] := @aer_grid_capacity R C0 C A H eps ep.
exists (Num.max b r); split; first by rewrite lt_max r1 orbT.
move=> multi P t0 tb te a0 B K C1 Q0 a I U Z dU dZ D Y J0
  k x mu p2 base large k4 price c2 start path single rev S take.
move: large; rewrite ge_max=> /andP[big high].
have [wide stronger enough room gap] := cap _ high.
have hit := witness multi P t0 tb te a0 B K C1 Q0 a I U Z dU dZ D Y J0
  p2 base big k4 price path.
have time := (andP (aer_excess_times path)).1.
have lip t u (it : t0 <= t <= te) (iu : t0 <= u <= te) :=
  le_trans (aer_excess_movement path it iu) (ler_wpM2r (normr_ge0 _) c2).
apply: (@aer_grid_path R X J G Q (d mu) mu B eps k S x H C (M B) A multi t0 tb te
  C0 theta e a I D J0 take wide pos room gap time start lip hit).
move=> t band level tilt transition.
have it : t0 <= t <= te by rewrite (le_trans time (andP band).1) (andP band).2.
have ip : 0 < I t by rewrite (aer_excess_identity path it) (real_exponential_positive laws).
have [lo hi] := @aer_grid_strength R C0 B eps multi (I t) (D t) (J0 t)
  c1 (lt_le_trans (lt_trans ltr01 r1) high) stronger enough (ltW ip)
  tilt transition (fun h => single h t band).
exact (@aer_grid_witness_cube R m mu B eps k x (M B* E t) (a t)
  (mulr_gt0 (lt_le_trans ltr01 wide) (real_exponential_positive laws _))
  level (rev _ band level lo hi)).
Qed.
End GridStrongRoute.
