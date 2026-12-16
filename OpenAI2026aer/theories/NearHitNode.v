(** OpenAI (2026), Proposition 4.3. The vertical comparison
    with constants independent of the generation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From Federer Require Import MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP MeasureSubsetIntegral LebesgueScalarMeasure.
From OpenAI2026aer Require Import InwardCalculus ContactInterval ContactPrimitive
  ContactPotential ContactTransfer.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SeparationEnvelope NearHitRates NearHitWeight
  NearHitCumulative NearHitScalar NearHitExclusion NearHitCost.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section NearHitNode.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

Local Notation L := (@RealExponential.logarithm R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation range := (@aer_near_hit_range R).
Local Notation cost := (@aer_near_hit_cost R).
Local Notation env := (@aer_separation_envelope R).
Local Notation int a b f v := (is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
  (real_total_integrand f) v%:E).

Variables (C Cs K Cf B : R).
Local Notation c := (@aer_far_coefficient R).

(** Source for [aer_near_hit_node]: blueprint ct:separated,
    eq:ct:nearhit-scalar through eq:ct:nearhit-surplus. Here H
    is the part of the background retained in the integral.
    The number b bounds the absolute mass at the hit, with
    any loss incurred on replacing the periodic kernel by the
    Euclidean kernel. The sources and the generation are
    chosen after the threshold. *)
Theorem aer_near_hit_node :
  1 <= C -> 0 <= Cs -> 0 <= K -> 0 <= Cf -> 0 <= B ->
  exists x0 : R, 2 <= x0 /\
  forall T J i s v rho (M P Q F H : R -> R) b,
    let g := env J T i in
    let A := fun t => t^+2*M t in
    let S := fun t => 2*M t-P t-C*Q t+c T*F t in
    let f := fun t => t*(S t-H t) in
    x0 <= L T -> (L T)^+201 <= T -> 0 < s -> s <= v -> 2*v <= rho ->
    0 <= S s ->
    (forall t, s <= t <= rho ->
      [ /\ 0 <= Q t, 0 <= F t <= P t, 0 <= H t, F t <= Cf*g t &
        exists a, D A t a /\ t*(2*M t-P t-H t) <= a ]) ->
    (exists G : line -> line, continuous G /\ forall t, s <= t <= rho -> f t = G t) ->
    (forall t, s <= t <= rho -> exists z, 0 <= z /\ int s t f z) ->
    g v <= b+(P v+Q v) -> b <= Cs*(P v+Q v)+g v/2 ->
    (forall r, v <= r <= 2*v -> exists d, D S r d /\ r*d <= K*g v) ->
    A rho <= (B/T)*(v^+2*g v) -> range T*s < v.
Proof.
move=> c1 cs kp cf bn.
have [x0 [beta [theta [x2 bp /andP[tp th] ident [kt choice]]]]] :=
  @aer_near_hit_threshold R Cf Cs K B cs kp cf bn.
exists x0; split=> // T J i s v rho M P Q F H b g A S f
  big power sp sv room init pos [G [cg same]] sign low high slope top.
have vp := lt_le_trans sp sv.
have vr : v+theta*v <= 2*v.
  have le := ler_wpM2r (ltW vp) th.
  by lra.
have big' := le_trans x2 big.
have [_ bounds /andP[ht _]] := @aer_near_hit_range_size R T big' power.
have [q [qp eq1 eq2 small]] := choice T big power.
have [Z [start der]] := @aer_near_hit_cumulative R s rho f G sp cg same sign.
rewrite ltNge; apply/negP=> early.
have upper r (it : s <= r <= rho) : F r <= Cf*g r.
  by have [_ _ _ up _] := pos r it.
have [bound prim] := @aer_near_hit_primitive R Cf T F J i s v rho cf big' power
  sp sv early upper.
have ep : 0 < g v := real_exponential_positive laws _.
have ip := mulr_ge0 (sqr_ge0 v) (ltW ep).
have later : range T*s < v.
  apply: (@aer_near_hit_exclusion R M P Q F H Z
    (@aer_near_hit_weight R J T i (cost Cf T)) C (c T) s rho v (g v)
    K beta theta b Cs (range T) q c1 bounds sp sv (le_trans vr room)
    init start _ _ ep kp bp (introT andP (conj tp th)) ident kt low high _
    ht qp small (le_trans bound (ler_wpM2r ip eq1)) (le_trans top (ler_wpM2r ip eq2))).
  - move=> t it; have [q0 ft ht' _ _] := pos t it.
    have [_ nz _] := der t it; split=> //; exact (prim t it).1.
  - move=> t it; have [_ _ _ _ da] := pos t it.
    have [dz _ _] := der t it; split=> //; exact (prim t it).2.
  by move=> r /andP[v0 rw]; apply: slope; rewrite v0 (le_trans rw vr).
by move: later; rewrite ltNge early.
Qed.
End NearHitNode.
