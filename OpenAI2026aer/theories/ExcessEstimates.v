(** OpenAI (2026), Lemma 5.2. Estimates on the full run. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessFuture ExcessControl ExcessLevels
  ExcessSpeed ExcessRootScale ExcessGrowthRate ExcessGrowthPay ExcessRun
  ExcessBank ExcessRatio ExcessRegularTime ExcessReserve ExcessScalarUse
  ExcessLargeParameters.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessEstimates.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables (u v z e T F L0 C0 Q0 : R)
  (A I Z dA f R0 J : line -> line) (G D Y : R -> R).
Local Notation a0 := (F^+2).
Local Notation path := (fun t => v <= t <= e).
Local Notation grow := (fun (U : R -> R) t => E t^+2*U (E t)).
Local Notation W := (grow G).
Local Notation a := (fun t => 2*t-L (I t)).
Local Notation cost := (fun t => ((a t)^+20)^-1*I t).
Local Notation eta := (E (-(2*F))).

(** Source for [aer_excess_estimates]: blueprint eq:ex:derivatives
    and ex:bands. All estimates extend to both ends of
    the interval. The balance begins at the contact
    radius, before the start of the run. *)
Record aer_excess_estimates (L1 : R) : Prop := {
  aer_excess_estimates_run : @aer_excess_run R v z T a0 10 F L0 A W e I;
  aer_excess_estimates_balance : @aer_excess_balance R u z Q0 A Z dA f (grow D) (grow Y) R0 J;
  aer_excess_estimates_rate : forall t, path t -> `|f t| <= L1*I t;
  aer_excess_estimates_error : forall t, path t -> J t <= cost t;
  aer_excess_estimates_reserve : forall t, path t -> J t <= I t/4;
  aer_excess_estimates_speed : forall t r, path t -> path r ->
    `|a t-a r| <= L1* `|t-r| /\ `|f t/I t-f r/I r| <= L1* `|t-r|;
  aer_excess_estimates_scalar : forall t, path t -> A t <= C0*(grow D t+grow Y t)+cost t
}.

Variables (C : R) (g : R -> R).
Local Notation L1 := (@aer_excess_regular_constant R 10 C L0).
Local Notation B := (5*C*E (2*10)*L0).
Local Notation M := (2+10+(L0+1)).
Hypotheses (t1 : 1 < T) (large : 20 <= F) (logT : L T <= F/2)
  (high : F^+4 <= T) (gain : 20*L T <= F)
  (cn : 0 <= C) (l1 : 1 <= L0) (lf : L0 <= F) (uv : u <= v)
  (run : @aer_excess_run R v z T a0 10 F L0 A W e I)
  (bank : @aer_excess_balance R u z Q0 A Z dA f (grow D) (grow Y) R0 J)
  (rate : @aer_excess_rate_law R v z T C W f g)
  (pay : forall t, path t -> J t <= eta/4*(W t+E (2*t-T)))
  (charge : forall t, path t -> grow D t <= W t)
  (bound : forall t, path t -> A t <= W t)
  (scalar : forall s, E v <= s -> 2*T*s <= E z ->
    G s <= C0*(D s+Y s)+E (-T)/2).

(** Source for [aer_excess_estimates_supply]: blueprint
    eq:ex:derivatives and eq:ex:maximiser-bounds.
    Keep the power saving furnished by the small
    background term in both scalar inequalities. *)
Theorem aer_excess_estimates_supply : aer_excess_estimates L1.
Proof.
have tp := lt_trans ltr01 t1.
have tn := ltW tp.
have k2 : (2:R) <= 10 by rewrite ler_nat.
have f4 : 4 <= F := le_trans (ltac:(by rewrite ler_nat) : (4:R) <= 20) large.
have f2 : 2 <= F := le_trans (ltac:(by rewrite ler_nat) : (2:R) <= 20) large.
have fp := lt_le_trans (ltr0n R 20) large.
have ep := ltW (real_exponential_positive laws (-(2*F))).
have [small _] := @aer_excess_level_room R T F f4 high L0 l1 lf.
have reg := @aer_excess_regular_time R 10 C L0 k2 cn l1 u v z e T a0 F Q0 eta
  A W I Z dA f g (grow D) (grow Y) R0 J tn f2 uv run bank rate ep small pay charge.
have value t (it : path t) :=
  @aer_excess_regular_value R 10 L0 u v z e T a0 F A W I uv run t it.
have cap t (it : path t) : 0 < a t <= T/2.
  have [lo hi] := andP (aer_excess_run_levels run it).
  exact (introT andP (conj (lt_le_trans (exprn_gt0 2 fp) lo) hi)).
have bl : B <= L1.
  have mn : 0 <= M := addr_ge0 (addr_ge0 (ler0n R 2) (ler0n R 10))
    (addr_ge0 (le_trans ler01 l1) ler01).
  have bn := mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 5) cn)
    (ltW (real_exponential_positive laws (2*10)))) (le_trans ler01 l1).
  have bm : B <= B+B*M by rewrite lerDl (mulr_ge0 bn mn).
  by apply: (le_trans bm); rewrite /L1 /aer_excess_regular_constant lerDr.
constructor=> //.
- move=> t it; have [ip _ _ _] := value _ it.
  have [_ le _] := @aer_excess_regular_rate R 10 C L0 k2 cn l1 u v z e T a0 F
    A W I f g tn f2 uv run rate t it.
  exact (le_trans le (ler_wpM2r (ltW ip) bl)).
- move=> t it; have [_ eqn _ hi] := value _ it.
  have [low end0] := andP (cap _ it).
  have ok : 0 < a t <= T by apply/andP; split=> //; lra.
  exact (@aer_excess_reserve R T F L0 20 t (a t) (I t) (J t) (W t) tp lf gain
    ok eqn hi (@pay _ it)).
- exact (@aer_excess_regular_reserve R 10 L0 u v z e T a0 F eta
    A W I J tn uv run ep small pay).
move=> t it; have [_ eqn _ _] := value _ it.
exact (@aer_excess_scalar_power R T F C0 G D Y (ltW t1) f4 logT v z scalar
  20 t (I t) (A t) (a t) high large (andP it).1 (aer_excess_run_room run it)
  (cap _ it) eqn (@bound _ it)).
Qed.
End ExcessEstimates.
