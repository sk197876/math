(** OpenAI (2026), Propositions 7.3 and 7.4.
    A witnessing scale for a nonzero quantity controlled by t. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From OpenAI2026aer Require Import FailureTent InitialInfluence CurvaturePower.
From OpenAI2026aer Require Import TentGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CentreWitness.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Variable F : set (X * R).
Local Notation B := (@metric_closed_ball R X).
Local Notation U := (@metric_open_ball R X).
Variable K : R.
Hypotheses (limits : aer_failure_limits F K) (k1 : 1 < K)
  (bound : forall x ell, F (x,ell) -> ell <= 1).
Local Notation t := (aer_tent F).
Variables (a A : R).
Hypotheses (ap : 0 < a) (Ap : 0 < A).

(** Source for [aer_centre_witness]: blueprint ce:weights,
    eq:ce:witness. First fix the relative radius a of the inward
    balls. Then choose one range of outer radii for all the powers
    of t occurring in eq:ce:geometry. *)
Theorem aer_centre_witness :
  exists d, 0 < d /\
  forall r, 0 < r <= d -> forall y, N y <= A*r ->
  forall (j : nat) (C z : R), (0 < j)%N -> 0 <= C ->
    0 < z -> z <= C*(t y)^+j ->
    exists x ell, [ /\ F (x,ell), 0 < ell <= 1, N (x-y) < ell,
      4*(a*ell) <= r/2 & z <= (C*2^+j)*ell^+j ].
Proof.
have pos : 0 < 4*a by rewrite mulr_gt0.
have ep : 0 < 1/2/(4*a) by rewrite !divr_gt0.
have [d [dp pick]] := aer_tent_small_witness limits k1 bound Ap ep.
exists d; split=> // r rr y yr j C z jp cp zp height.
have active : 0 < t y.
  apply: contrapT=> off.
  have nil := aer_tent_off_influence limits bound jp (ltW zp) height off.
  by rewrite nil ltxx in zp.
have [x [ell [fx es near deep small]]] := pick r rr y yr active.
exists x, ell; split=> //; last exact (aer_tent_witness_power limits bound deep cp height).
rewrite mulrA mulrC -ler_pdivlMr //.
by move: (ltW small); rewrite mul1r mulrC -mulrA.
Qed.

(** Source for [aer_centre_height]: blueprint ce:center,
    eq:ce:geometry and eq:ce:influence. The quadratic bound gives
    a linear bound with the same coefficient for distance at most
    one. *)
Lemma aer_centre_height (y : X) (j : nat) (C z rho : R) :
  (2 <= j)%N -> 0 <= C -> 0 <= z -> z <= C*(t y)^+j ->
  0 <= rho <= 1 -> N y <= A*rho ->
  [ /\ z <= C*A^+2*rho^+2, z <= C*A^+2*rho &
    ~ aer_influence F y -> z = 0 ].
Proof.
move=> j2 cp z0 height /andP[rp r1] near.
have sq := aer_tent_quadratic limits bound j2 cp height near.
split=> //.
- apply: (le_trans sq); rewrite expr2.
  exact (ler_wpM2l (mulr_ge0 cp (sqr_ge0 _)) (ler_piMr rp r1)).
have jp := leq_trans (erefl true : (1 <= 2)%N) j2.
exact (aer_tent_off_influence limits bound jp z0 height).
Qed.

End CentreWitness.
