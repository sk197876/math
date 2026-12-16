(** OpenAI (2026), Lemma 5.2. The envelope up to the first terminal level. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessFuture ExcessControl ExcessLevels
  ExcessSpeed ExcessRootScale ExcessGrowthRate ExcessGrowthPay ExcessRun.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessRunSupply.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables K C P : R.
Local Notation cap m T N := (fun t => E (2*t-T-m%:R*t+N)).
Local Notation path := (fun a b t => a <= t <= b).
Local Notation factor := (fun t u => E (K*(u-t))).

(** Source for [aer_excess_run_supply]: blueprint eq:ex:future
    to eq:ex:dilations. At a maximiser it suffices to have
    scalar control when the charge exceeds the benchmark.
    The whole-mass bound leaves room above such scales. *)
Theorem aer_excess_run_supply :
    2 <= K -> 0 <= C -> 0 < P ->
    exists L0 : R, 1 <= L0 /\
    forall (m : nat) (a b T a0 N Q r : R) (A W : line -> line)
      (Z f g D Y : R -> R),
    a <= b -> 0 < T -> N <= T/8 -> b <= 0 -> 2 <= r ->
    (m%:R+1)*(r-b) <= T/8 -> a0+L L0 < T/2 ->
    W a = E (2*a-a0) ->
    (forall t, path a b t -> {for t, continuous A}) ->
    (forall t, path a b t -> {for t, continuous W}) ->
    (forall t, path a b t -> A t <= W t) ->
    (forall t, path a b t -> W t <= E (2*t-a0)) ->
    (forall t, path a b t -> W t <= cap m T N t) ->
    1 <= Q -> @aer_excess_rate_law R a b T C W f g ->
    (forall t, path a b t -> diff Z t (f t)) ->
    (forall t, path a b t -> 0 <= Z t <= A t) ->
    (forall t, path a b t -> f t <= 2*A t-D t-Q*Y t) ->
    (forall t, path a b t -> 0 <= Y t) ->
    (forall t, path a b t -> t+r < b -> E (2*t-T/2) <= W t -> W t <= P*(D t+Y t)) ->
    exists e I, @aer_excess_run R a b T a0 K r L0 A W e I.
Proof.
move=> k2 cn pp.
have [L0 [l1 paid]] := @aer_excess_growth_payment R K C P k2 cn pp.
exists L0; split=> // m a b T a0 N Q r A W Z f g D Y
  ab tp small bn r2 room start hit ca cw aw upper full q1 rate dz bank source yn cost.
have rp : 0 <= r by lra.
have hp := real_exponential_positive laws (2*b-T-m%:R*b+N).
have lp := lt_le_trans ltr01 l1.
have low : 0 <= L L0 by rewrite -real_logarithm_one real_logarithm_order ?ltr01.
have short : a0 <= T/2 by lra.
have top := @aer_excess_top_level R b T N r m small bn rp room.
have top0 : cap m T N b <= E (2*b-T/2).
  by apply: (le_trans top); rewrite real_exponential_order; lra.
have bound t (it : path a b t) := le_trans (aw _ it) (full _ it).
have ib := introT andP (conj ab (lexx b)).
have large t := @aer_excess_dilation_room R b T N r m tp small bn rp room t.
apply: (@aer_excess_run_exists R a b T a0 K r L0 A W (cap m T N b)
  ab k2 hp l1 start short top0 (bound _ ib) ca cw aw upper hit).
- move=> I env t it h.
  have hi := @aer_excess_envelope_cap R a b T K N m k2 A I env bound t it.
  exact (large t (le_trans h hi)).
move=> t it h growth.
have open0 := large t (le_trans h (full t it)).
have guard : t+2 <= b by lra.
exact (paid a b T Q W A Z f g D Y (ltW tp) q1 rate dz bank source t
  (andP it).1 guard h growth (yn t it) (cost t it open0 h)).
Qed.
End ExcessRunSupply.
