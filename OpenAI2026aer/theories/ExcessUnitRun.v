(** OpenAI (2026), Lemma 5.2. The envelope in the coordinates of the unit chart. *)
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
  ExcessParameters ExcessStartRates ExcessLargeParameters ExcessScalarUse.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessUnitRun.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation grow := (fun (U : R -> R) v => E v^+2*U (E v)).
Variables K C P : R.

(** Source for [aer_excess_unit_run]: blueprint ex:envelope.
    The start is prescribed by the charge hit, and
    the end by the level of the future envelope. The
    scalar hypothesis concerns only radii with room
    for the full family of cells. *)
Theorem aer_excess_unit_run :
    2 <= K -> 0 <= C -> 0 < P ->
    exists L0 : R, 1 <= L0 /\
    forall (m : nat) (s v T F N Q : R) (G D Y : R -> R) (A : line -> line)
      (Z dA f g H J : R -> R),
    let W := grow G in
    let rho := @aer_excess_roof R T F in
    let a := L v in
    let b := L rho in
    let path := fun t => a <= t <= b in
    0 < s -> s <= v -> v <= rho ->
    1 < T -> 4 <= F -> L T <= F/2 -> F^+4 <= T ->
    16*(m%:R+1) <= F -> N <= F -> L0 <= F ->
    continuous (W : line -> line) ->
    W a = E (2*a-F^+2) ->
    (forall t, path t -> A t <= W t) ->
    (forall t, path t -> W t <= E (2*t-F^+2)) ->
    (forall t, path t -> W t <= E (2*t-T-m%:R*t+N)) ->
    @aer_excess_balance R (L s) b Q A Z dA f (grow D) (grow Y) H J ->
    @aer_excess_rate_law R a b T C W f g ->
    (forall z, v <= z -> 2*T*z <= rho ->
      G z <= P*(D z+Y z)+E (-T)/2) ->
    exists e I, @aer_excess_run R a b T (F^+2) K F L0 A W e I.
Proof.
move=> k2 cn pp.
have [L0 [l1 build]] := @aer_excess_envelope_supply R K C (2*P) k2 cn
  (mulr_gt0 (ltr0n R 2) pp).
exists L0; split=> // m s v T F N Q G D Y A Z dA f g H J W rho a b path
  sp sv vr t1 fp lt up wide bound low cw hit aw upper full bank rate cells.
have vp := lt_le_trans sp sv.
have rp := lt_le_trans vp vr.
have tp := lt_trans ltr01 t1.
have ua : L s <= a by rewrite /a real_logarithm_order.
have ab : a <= b by rewrite /a /b real_logarithm_order.
have ln : 0 <= L T by rewrite -real_logarithm_one real_logarithm_order ?ltr01 // ltW.
have roof : -10*F <= b <= 0.
  by rewrite /b /rho /aer_excess_roof (real_logarithm_exponential laws);
    apply/andP; split; lra.
have [hi room _] := @aer_excess_initial_room R T F m fp wide up (andP roof).1.
have f2 : 2 <= F by lra.
have [_ start] := @aer_excess_level_room R T F fp up L0 l1 low.
apply: (build m a b (L s) T (F^+2) N Q F A W Z dA f g (grow D) (grow Y) H J
  ua ab tp (le_trans bound hi) (andP roof).2 f2 room start hit
  (fun t _ => cw t) aw upper full bank rate).
have scalar z : E a <= z -> 2*T*z <= E b ->
    G z <= P*(D z+Y z)+E (-T)/2.
  by rewrite /a /b (real_exponential_logarithm laws vp)
    (real_exponential_logarithm laws rp); exact (cells z).
exact (@aer_excess_scalar_use R T F P G D Y (ltW t1) fp lt a b scalar).
Qed.
End ExcessUnitRun.
