(** OpenAI (2026), Lemma 6.3. The threshold ball of a path. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  CoveringFamilyUP MetricClosedBalls FiniteCoverMeasureBounds
  TopologicalBorel BorelFamilyBasic BorelFunctionUP BorelFunctionBasic.
From OpenAI2026aer Require Import IntegralCauchy GridVisit GridGrowth GridPacked Witnesses.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridPath.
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

(** Source for [aer_grid_path]: blueprint pk:completion
    following eq:pk:bottom-remainder. The first parameter
    t0 is the logarithm of the threshold radius. Its
    level is at most half the first level of the band. *)
Theorem aer_grid_path (G : set X) (x : X) (H C M A : R)
    (multi : bool) (t0 tb te C0 theta e : R) (a I D Y : R -> R) :
    @aer_grid_spread R X J T Q d mu B eps k G ->
    1 <= M -> 0 < C -> C* H <= W -> C* A <= B/2 ->
    t0 <= tb -> a t0 <= B/2 ->
    (forall t u, t0 <= t <= te -> t0 <= u <= te ->
      `|a t-a u| <= C* `|t-u|) ->
    @aer_witness_scales R multi tb te B C0 theta e a I D Y ->
    (forall t, tb <= t <= te -> B+1 < a t < 2* B-1 ->
      (if multi then (10* C0)^-1 else pow B (-e))* I t <= D t ->
      (multi -> Y t <= theta* I t) ->
      exists g j, visit H x (M* E t) (a t) g j) ->
    cb x (A* E t0) `<=` G.
Proof.
move=> spread wide cp room gap start low lip [r [u [len hit pair]]] cubes.
have times i (ir : (i < r)%N) : t0 <= u i <= te.
  have [/andP[lo hi] _ _ _] := hit i ir.
  by rewrite (le_trans start lo) hi.
apply: (spread x H C M (A* E t0) u (fun i => a (u i)) r
  (le_trans ler01 wide) cp room len).
- move=> i ir.
  have [/andP[lo hi] /andP[lv _] _ _] := hit i ir.
  have base : t0 <= t0 <= te by rewrite lexx (le_trans (le_trans start lo) hi).
  apply: (@aer_grid_start R C A M B t0 (u i) (a t0) (a (u i))
    cp wide gap (le_trans start lo) low _ (lip _ _ (times i ir) base)).
  by lra.
- move=> i j ij jr.
  have [lt jump] := pair i j ij jr.
  by split=> //; [exact: ltW | exact (lip _ _ (times j jr) (times i (ltn_trans ij jr)))].
move=> i ir; have [time lv dh y] := hit i ir.
exact (cubes _ time lv dh y).
Qed.
End GridPath.
