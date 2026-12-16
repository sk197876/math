(** OpenAI (2026), Lemma 6.3. A terminal cube containing the threshold ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  CoveringFamilyUP MetricClosedBalls.
From OpenAI2026aer Require Import IntegralCauchy FluxControlled FluxMarked PackingTerminal GridVisit GridSubsequence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridCapture.
Variable R : realType.

Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Variables (X : metricType R) (J : countType) (T : finType).
Variables (Q : T -> J -> set X) (d : T -> J -> R) (mu : set X -> \bar R).
Variables (L B H : R) (k : nat) (x : X).
Local Notation marked t := (@aer_flux_marked X J (Q t) R setT (d t) mu
  L (E (-(2* B))) (E (-B)) k).
Local Notation controlled t := (@aer_flux_controlled X J (Q t) R setT (d t) mu).
Local Notation cb := (@metric_closed_ball R X).
Local Notation visit := (@aer_grid_visit R X J T Q d mu L B H k x).
Local Notation final t := (@aer_packing_terminal X J (Q t) R (marked t) (d t)).

(** Source for [aer_grid_capture]: blueprint pk:completion.
    Every witness supplies a cube, and all these cubes
    contain the threshold ball. Retain the ball after the
    choice of one grid and the passage to a terminal cube. *)
Theorem aer_grid_capture (S W C M R0 : R) (u a : nat -> R) (r n : nat) :
    0 < L -> 0 <= S -> 0 <= M -> 0 < C ->
    C* H <= W -> S* L^+10 <= E W -> (#|T|* n < r)%N ->
    (forall i, (i < r)%N -> R0 <= M* E (u i)) ->
    (forall i j, (i < j)%N -> (j < r)%N ->
      [ /\ u i <= u j, W <= a j-a i &
        `|a j-a i| <= C* `|u j-u i| ]) ->
    (forall i, (i < r)%N -> exists t j, visit (M* E (u i)) (a i) t j) ->
    exists t j, final t S n j /\ cb x R0 `<=` Q t j.
Proof.
move=> lp sn mn cp size cost many base steps cubes.
have pos : (0 < r)%N := leq_ltn_trans (leq0n _) many.
have [t0 [j0 first]] := @cubes 0%N pos.
have pick i : exists p : (T*J)%type, (i < r)%N -> visit (M* E (u i)) (a i) p.1 p.2.
  case: (ltnP i r)=> ir.
  - have [t [j h]] := @cubes i ir; by exists (t,j).
  by exists (t0,j0).
have [pair select] := choice pick.
pose f i := (pair i).1.
pose v i := (pair i).2.
have hit i (ir : (i < r)%N) : marked (f i) (v i) /\ cb x R0 `<=` Q (f i) (v i).
  have chosen := @select i ir.
  split; first exact (aer_grid_visit_marked chosen).
  have [_ inc _ _] := chosen.
  by move=> y hy; exact (inc y (le_trans hy (@base i ir))).
apply: (@aer_grid_terminal_cover X J T f v Q (fun t => marked t)
  R d S (cb x R0) r hit _ n many).
move=> i j ij jr eqn.
have [uv gap speed] := @steps i j ij jr.
have next : visit (M* E (u j)) (a j) (f i) (v j) by rewrite eqn; exact (@select j jr).
exact (@aer_grid_visit_nested R X J T Q d mu L B H k x
  S W C M (u i) (u j) (a i) (a j) (f i) (v i) (v j)
  lp sn mn cp size cost uv gap speed (@select i (ltn_trans ij jr)) next).
Qed.
End GridCapture.
