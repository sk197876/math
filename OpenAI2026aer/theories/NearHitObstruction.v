(** OpenAI (2026), Proposition 4.3. Exclusion of the tests
    close to the entrance scale. *)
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
  NearHitCumulative NearHitScalar NearHitExclusion NearHitCost NearHitNode NearHitTransfer NearHitMargin.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section NearHitObstruction.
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


(** Source for [aer_near_hit_room]: blueprint eq:ct:nearhit-scalar.
    The doubled intervals below the upper strip lie in the test range. *)
Lemma aer_near_hit_room (v r : R) :
  0 < v -> v <= r -> v <= 2*r /\ (v < r/16 -> 4*v <= r /\ 2*v <= r).
Proof. by move=> vp vr; split; [lra | move=> low; split; lra]. Qed.

(** Source for [aer_near_hit_obstruction]: blueprint
    eq:ct:nearhit-scalar through eq:ct:remote-side.
    W and U are the two periodised averages. X is the local
    Euclidean average of the positive control. All the
    comparisons use the same spatial cut-off. *)
Theorem aer_near_hit_obstruction :
  1 <= C -> 0 <= Cs -> 0 <= K -> 0 <= Cf -> 0 <= B ->
  exists x0 : R, 2 <= x0 /\
  forall T J i e s rho (M P Q F H W U X V : R -> R) h,
    let g := env J T i in let d := E (-T) in
    let A := fun t => t^+2*M t in
    let S := fun t => 2*M t-P t-C*Q t+c T*F t in
    1 <= T -> x0 <= L T -> (L T)^+201 <= T -> 0 <= J ->
    0 <= e <= 1 -> 0 < s -> s <= rho -> rho <= 1 ->
    0 <= h -> h+e/2*V s <= U s ->
    (forall t, s <= t <= rho -> exists z, 0 <= z /\
      int s t (fun r => r*(U r-e/2*V r)) z) ->
    (forall t, 0 < t -> exists a, D S t a /\ `|t*a| <= K*W (2*t)) ->
    (forall t, 0 < t -> exists a, D H t a) ->
    (forall t, s <= t <= rho ->
      [ /\ d <= V t, 0 <= H t <= e/4*V t, `|U t-S t| <= e/4*d &
        `|W t-X t| <= e/4*d ]) ->
    (forall t, s <= t <= rho ->
      [ /\ 0 <= Q t, 0 <= F t <= P t, F t <= W t,
         X t <= Cs*(P t+Q t)+e/16*d &
         exists a, D A t a /\ t*(2*M t-P t-H t) <= a ]) ->
    (forall t, s <= t <= rho -> W t <= Cf*g t) ->
    (forall t, rho/16 <= t <= 2*rho -> W t < g t) ->
    (forall v, 0 < v <= rho -> A rho <= (B/T)*(v^+2*g v)) ->
    forall v, s <= v <= rho -> v <= range T*s -> W v < g v.
Proof.
move=> c1 cs kn cf bn.
have [x0 [x2 node]] := @aer_near_hit_node R C Cs (K*Cf) Cf B
  c1 cs (mulr_ge0 kn cf) cf bn.
exists x0; split=> // T J i e s rho M P Q F H W U X V h g d A S
  t1 high power jn /andP[en e1] sp sr r1 hn sign cumulative slope dh
  cost0 dat upper top energy v it early.
have /andP[sv vr] := it.
have vp := lt_le_trans sp sv.
have rp := lt_le_trans vp vr.
have [twice inside] := aer_near_hit_room vp vr.
case: (leP (rho/16) v)=> test.
- by apply: top; apply/andP.
have [room short] := inside test.
have ds t (tp : 0 < t) : exists a, D S t a.
  by have [a [der _]] := slope t tp; exists a.
have basic t (st : s <= t <= rho) :
    [ /\ d <= V t, 0 <= H t <= e/4*V t & `|U t-S t| <= e/4*d ].
  by have [dv hh gap _] := cost0 t st.
have [_ init cont pos] := @aer_near_hit_margin R U S V H s rho e d h
  sp sr en hn sign basic ds dh cumulative.
rewrite ltNge; apply/negP=> hit.
have [qn /andP[fn fp] _ pay _] := dat v it.
have [_ _ _ gap] := cost0 v it.
have [bot cap] := @aer_near_hit_transfer R T J i v e (W v) (X v)
  (P v) (Q v) Cs t1 jn vp (le_trans vr r1) e1 (le_trans fn fp) qn hit gap pay.
have diff t (st : s <= t <= rho) :
    [ /\ 0 <= Q t, 0 <= F t <= P t, 0 <= H t, F t <= Cf*g t &
      exists a, D A t a /\ t*(2*M t-P t-H t) <= a ].
  have [q0 ft fw _ der] := dat t st.
  have [_ /andP[h0 _] _] := basic t st.
  by split=> //; exact (le_trans fw (upper t st)).
have tail r (bt : v <= r <= 2*v) : exists a, D S r a /\ r*a <= K*Cf*g v.
  have [a [da le]] := slope r (lt_le_trans vp (andP bt).1).
  have cmp := @aer_near_hit_doubled R T J i s v rho Cf K W t1 sp sv room cf kn upper r bt.
  exists a; split=> //; exact (le_trans (ler_norm _) (le_trans le cmp)).
have gt := node T J i s v rho M P Q F H (W v) high power sp sv short
  init diff cont pos bot cap tail (energy v (introT andP (conj vp vr))).
by move: gt; rewrite ltNge early.
Qed.
End NearHitObstruction.
