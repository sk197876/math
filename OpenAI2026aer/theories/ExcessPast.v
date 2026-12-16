(** OpenAI (2026), Section 5. The path up to the threshold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealPower RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessFuture ExcessControl ExcessLevels
  ExcessSpeed ExcessRootScale ExcessTruncate ExcessRun ExcessCellCost ExcessScalarUse ExcessRegularTime
  ExcessWindow ExcessBank ExcessEstimates ExcessTimeCosts ExcessInitialSplit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessPast.

Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables (T F b C Q L0 s v r e : R) (G M P Y : R -> R)
  (I Z dA f H J : line -> line).
Local Notation grow := (fun (u : R -> R) t => E t^+2*u (E t)).
Local Notation x := (L v).
Local Notation a := (F^+2).
Local Notation A := (grow M).
Local Notation d := ((8*C)^-1).
Local Notation z := (E (-a)).
Local Notation cost := ((a^+20)^-1).
Local Notation level := (fun t => 2*t-L (I t)).
Local Notation recent := (fun t => L s <= t <= x).
Local Notation prior := (fun t => L s <= t <= L r).
Local Notation price := (fun t => E t^+2*z).
Local Notation clock0 := (@aer_excess_clock R T F b G s v r e A I).
Local Notation data := (@aer_excess_estimates R (L s) x (L r) e T F b C Q
  A I Z dA f H J G P Y L0).
Local Notation early := (fun t => recent t -> A t <= C*(grow P t+grow Y t)+I x/8).
Local Notation guard := (forall t, recent t -> E x/a^+24 <= E t ->
  f t <= E t^+2*((a^+24)^-1*z)).

(** Source for [aer_excess_history]: blueprint ex:initialization.
    These estimates concern the entire preceding interval
    and use the level of the initial threshold. *)
Record aer_excess_history : Prop := {
  aer_excess_history_value : 0 < I x;
  aer_excess_history_trap : I x <= price x /\ price x <= b*I x;
  aer_excess_history_range : a <= level x <= 2*a;
  aer_excess_history_order : A x <= I x;
  aer_excess_history_source : forall t, recent t -> f t <= 2*b*I x;
  aer_excess_history_scalar : forall t, early t;
  aer_excess_history_error : forall t, recent t -> cost*price t <= d*I x/2;
  aer_excess_history_split : guard -> Z x <= cost*I x
}.

Hypotheses (clock : clock0) (account : data) (cp : 1 <= C)
  (enough : 16*C*b <= a) (a1 : 1 <= a)
  (charges : forall u, 0 < u -> M u <= G u)
  (scalar : forall u, s <= u -> 2*T*u <= r ->
    G u <= C*(P u+Y u)+E (-T)/2).

(** Source for [aer_excess_past_bounds]: blueprint
    ex:initialization and eq:ex:threshold-cells.
    The comparison with the charge is valid on the
    earlier interval even though it need not be a
    subinterval of the future envelope. *)
Theorem aer_excess_past_bounds : aer_excess_history.
Proof.
have run := aer_excess_clock_run clock.
have b1 := aer_excess_clock_size clock.
have bank := aer_excess_estimates_balance account.
have [vp rp sv ix vr] := aer_excess_clock_intervals clock.
have bx : prior x := introT andP (conj sv (ltW vr)).
have env := aer_excess_run_envelope run.
have ip := aer_excess_envelope_positive env (aer_excess_run_value run) ix.
have [first last] := andP (aer_excess_run_levels run ix).
have limit := le_trans first last.
have upper := aer_excess_run_start run.
have [low high] := @aer_excess_threshold_value R a v b (I x) vp ip b1 first upper.
have bp := lt_le_trans ltr01 b1.
have price0 (t : R) (it : recent t) :=
  @aer_excess_earlier_cost R T a v (E t) C b (I x) vp
    (real_exponential_positive laws t) (andP (aer_excess_past clock it).2).2
    ip b1 cp a1 high enough limit.
have fv (t : R) (it : recent t) : A t <= price t.
  have sp := real_exponential_positive laws t.
  have [_ /andP[su uv]] := aer_excess_past clock it.
  have cap := le_trans uv (le_trans (ltW (andP (aer_excess_clock_order clock)).2)
    (ler_peMl (ltW rp) (ler1n R 2))).
  have bound := aer_excess_clock_budget clock (introT andP (conj su cap)).
  exact (ler_wpM2l (sqr_ge0 _) (le_trans (@charges _ sp) bound)).
have two : 2*b <= a.
  have start := ler_wpM2r (ltW bp) (ler_wpM2l (ler0n R 16) cp).
  by rewrite mulr1 in start; move: enough; lra.
have logb : L b <= a.
  have le := real_exponential_tangent laws (L b).
  by rewrite (real_exponential_logarithm laws bp) in le; lra.
have price1 : price x <= b*I x by rewrite /price (real_exponential_logarithm laws vp).
constructor=> //.
- by rewrite /price (real_exponential_logarithm laws vp).
- by apply/andP; split=> //; lra.
- exact (aer_excess_envelope_order env ix).
- move=> t it.
  have prior0 : prior t := introT andP (conj (andP it).1 (le_trans (andP it).2 (ltW vr))).
  have [_ dn yn _ jn] := aer_excess_balance_terms bank prior0.
  have qy := mulr_ge0 (le_trans ler01 (aer_excess_balance_cost bank)) yn.
  have paid := le_trans (fv _ it) (price0 _ it).1.
  by rewrite (aer_excess_balance_source bank prior0) -[2*b*I x]mulrA; lra.
- move=> t it.
  have step := le_trans (andP it).2 (andP ix).2.
  have [room _ _ _] := aer_excess_clock_room clock step.
  have su := (andP (aer_excess_past clock it).2).1.
  have sp := real_exponential_positive laws t.
  apply: (le_trans (ler_wpM2l (sqr_ge0 _) (le_trans (@charges _ sp) (@scalar _ su room)))).
  rewrite mulrDr mulrCA mulrDr.
  exact (lerD (lexx _) (price0 _ it).2.2).
- exact (fun t it => (price0 t it).2.1).
exact (@aer_excess_initial_split_source R (L s) (L r) Q A Z dA f (grow P)
  (grow Y) H J bank x a b (I x) bx a1 two (ltW ip) price1 fv).
Qed.
End ExcessPast.
