(** OpenAI (2026), Lemma 5.2. The log scale of the unit chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessFuture ExcessControl ExcessLevels
  ExcessSpeed ExcessRootScale ExcessGrowthRate ExcessGrowthPay ExcessRun
  ExcessBank ExcessRunSupply ExcessEnvelopeSupply
  ExcessParameters ExcessStartRates ExcessLargeParameters ExcessScalarUse
  ExcessUnitRun ExcessEstimates ExcessRegularTime.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessLogPath.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation grow := (fun (U : R -> R) v => E v^+2*U (E v)).
Variables C P : R.
Local Notation L1 := (@aer_excess_regular_constant R 10 C).

(** Source for [aer_excess_log_path]: blueprint ex:envelope.
    The positivity of the source integral holds from
    the first contact. The speed estimates are needed
    only from the threshold onwards. *)
Definition aer_excess_log_path (L0 : R) :=
  forall (m : nat) (s v T F N Q : R) (G D Y : R -> R) (A : line -> line)
    (Z dA f g H J : R -> R),
  let W := grow G in
  let rho := @aer_excess_roof R T F in
  let a := L v in
  let b := L rho in
  let path := fun t => a <= t <= b in
  let eta := E (-(2*F)) in
  0 < s -> s <= v -> v <= rho ->
  1 < T -> 20 <= F -> L T <= F/2 -> F^+4 <= T -> 20*L T <= F ->
  16*(m%:R+1) <= F -> N <= F -> L0 <= F ->
  continuous (W : line -> line) ->
  W a = E (2*a-F^+2) ->
  (forall t, path t -> A t <= W t) ->
  (forall t, path t -> W t <= E (2*t-F^+2)) ->
  (forall t, path t -> W t <= E (2*t-T-m%:R*t+N)) ->
  @aer_excess_balance R (L s) b Q A Z dA f (grow D) (grow Y) H J ->
  @aer_excess_rate_law R a b T C W f g ->
  (forall t, path t -> J t <= eta/4*(W t+E (2*t-T))) ->
  (forall t, path t -> grow D t <= W t) ->
  (forall z, v <= z -> 2*T*z <= rho ->
    G z <= P*(D z+Y z)+E (-T)/2) ->
  exists e I, @aer_excess_estimates R (L s) a b e T F L0 P Q
    A I Z dA f H J G D Y (L1 L0).

(** Source for [aer_excess_log_path_exists]: blueprint
    ex:envelope and eq:ex:dilations. The envelope
    constant is common to all starting scales. *)
Theorem aer_excess_log_path_exists :
    0 <= C -> 0 < P -> exists L0, 1 <= L0 /\ aer_excess_log_path L0.
Proof.
move=> cn pp.
have k2 : (2:R) <= 10 by rewrite ler_nat.
have [L0 [l1 build]] := @aer_excess_unit_run R 10 C P k2 cn pp.
exists L0; split=> // m s v T F N Q G D Y A Z dA f g H J W rho a b path
  eta sp sv vr t1 large lt high gain wide bound low cw hit aw upper full bank rate pay
  charge cells.
have vp := lt_le_trans sp sv.
have rp := lt_le_trans vp vr.
have ua : L s <= a by rewrite /a real_logarithm_order.
have f4 : 4 <= F := le_trans (ltac:(by rewrite ler_nat) : (4:R) <= 20) large.
have [e [I run]] := build m s v T F N Q G D Y A Z dA f g H J sp sv vr t1 f4
  lt high wide bound low cw hit aw upper full bank rate cells.
have inc t (it : a <= t <= e) : path t := introT andP
  (conj (andP it).1 (le_trans (andP it).2 (andP (aer_excess_run_time run)).2)).
exists e,I.
apply: (@aer_excess_estimates_supply R (L s) a b e T F L0 P Q A I Z dA f H J G D Y C g
  t1 large lt high gain cn l1 low ua run bank rate (fun t it => pay _ (inc _ it))
  (fun t it => charge _ (inc _ it)) (fun t it => aw _ (inc _ it))).
rewrite /a /b (real_exponential_logarithm laws vp) (real_exponential_logarithm laws rp).
exact cells.
Qed.
End ExcessLogPath.
