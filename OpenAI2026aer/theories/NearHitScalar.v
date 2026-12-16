(** OpenAI (2026), Proposition 4.3. The sign of the fixed
    source if the mass at a stopping scale is small. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import InwardCalculus.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section NearHitScalar.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

(** Source for [aer_near_hit_constants]: blueprint ct:separated,
    after eq:ct:nearhit-bank. Use an interval of relative length
    theta in the radius, instead of in its logarithm. *)
Lemma aer_near_hit_constants (C K : R) :
  0 <= C -> 0 <= K ->
  exists beta theta : R,
    [ /\ 0 < beta, 0 < theta <= 1/8, 8*beta*(C+1) = 1 &
         K*theta <= beta/2 ].
Proof.
move=> cp kp.
pose beta := (8*(C+1))^-1.
have c1 : 0 < 8*(C+1) by lra.
have bp : 0 < beta by rewrite /beta invr_gt0.
have bc : 8*beta*(C+1) = 1.
  by rewrite mulrC mulrA [(_+1)*8]mulrC /beta divff ?gt_eqF.
pose theta := beta/(2*(K+1)).
have k1 : 0 < 2*(K+1) by lra.
have tp := divr_gt0 bp k1.
have kt : theta*(2*(K+1)) = beta by rewrite /theta divfK ?gt_eqF.
have kb := mulr_ge0 kp (ltW tp).
have cb := mulr_ge0 cp (ltW bp).
exists beta,theta; split=> //.
- by apply/andP; split=> //; nra.
by nra.
Qed.

(** Source for [aer_near_hit_tilt]: blueprint
    eq:ct:nearhit-scalar. The estimate uses the total variation
    of the mass error, before any cancellation. *)
Lemma aer_near_hit_tilt (C beta E B M : R) :
  0 <= beta -> 8*beta*(C+1) = 1 ->
  E <= M+B -> M <= C*B + E/2 -> 4*beta*E <= B.
Proof.
move=> bp eq lo hi.
have le : E/2 <= (C+1)*B by nra.
have bd := ler_wpM2l (ltac:(by lra) : 0 <= 8*beta) le.
rewrite [leRHS]mulrA eq mul1r in bd.
by lra.
Qed.

(** Source for [aer_near_hit_source]: blueprint ct:separated,
    after eq:ct:nearhit-bank. The far part is a restriction
    of the tilt and keeps a fixed coefficient. *)
Lemma aer_near_hit_source (C c M P Q F : R) :
  1 <= C -> 0 <= Q -> c <= 1/2 -> 0 <= F -> F <= P ->
  2*M-P-C*Q+c*F <= 2*M-(P+Q)/2.
Proof.
move=> c1 qp cf fp le.
have low := ler_wpM2r qp c1.
have high := ler_wpM2r fp cf.
by lra.
Qed.

(** Source for [aer_near_hit_negative]: blueprint ct:separated,
    after eq:ct:nearhit-bank. The current scale need only
    furnish the lower bound for the stopping quotient. *)
Lemma aer_near_hit_negative (C beta theta E B M P L : R) :
  0 < beta -> 8*beta*(C+1) = 1 -> theta <= 1/8 ->
  0 <= E -> E <= M+B -> M <= C*B + E/2 ->
  L <= 2*P-B/2 -> P <= (beta*theta/8)*E -> L <= -beta*E.
Proof.
move=> bp bc small ep low high source p.
have minb := aer_near_hit_tilt (ltW bp) bc low high.
have le := ler_wpM2r (mulr_ge0 (ltW bp) ep) small.
by nra.
Qed.
End NearHitScalar.
