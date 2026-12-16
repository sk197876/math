(** OpenAI (2026), Propositions 7.3 and 7.4.
    Heights and witnesses in the horizontal coordinates of the centre. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From OpenAI2026aer Require Import FailureTent InitialInfluence CurvaturePower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TentGeometry.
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

(** Source for [aer_tent_size]: blueprint ce:center, following
    eq:ce:smallfailure. Use t(0) = 0 and the Lipschitz bound. *)
Lemma aer_tent_size y : 0 <= t y <= 1 /\ t y <= N y.
Proof.
have [origin _ _ _] := limits.
have low := (aer_tent_bounds ler01 bound y).1.
have high : t y <= 1.
  apply: (aer_tent_least ler01 bound ler01)=> x ell fx.
  have nx := inner_norm_nonnegative hB (x-y).
  by rewrite lerBlDr; exact (le_trans (bound fx) (ler_wpDr nx (lexx _))).
split; first by rewrite low high.
by have le := aer_tent_lipschitz ler01 bound y 0; rewrite origin !subr0 (ger0_norm low) in le.
Qed.

(** Source for [aer_tent_quadratic]: blueprint ce:center,
    eq:ce:geometry to the final assertion of Proposition 7.3.
    Here u is the base distance and A controls the horizontal
    coordinate. *)
Lemma aer_tent_quadratic y (j : nat) (a C A u : R) :
  (2 <= j)%N -> 0 <= C -> a <= C*(t y)^+j -> N y <= A*u ->
  a <= C*A^+2*u^+2.
Proof.
move=> j2 cp height dist.
have [size le] := aer_tent_size y.
have lo := le_trans le dist.
have pos := (andP size).1.
rewrite -mulrA -exprMn.
exact (le_trans height (ler_wpM2l cp (le_trans (aer_witness_power size j2)
  (lerXn2r 2 pos (le_trans pos lo) lo)))).
Qed.

(** Source for [aer_tent_off_influence]: blueprint ce:center,
    eq:ce:influence. *)
Lemma aer_tent_off_influence y (j : nat) (a C : R) :
  (0 < j)%N -> 0 <= a -> a <= C*(t y)^+j -> ~ aer_influence F y -> a = 0.
Proof.
move=> jp pos height off.
have zero : t y = 0.
  apply/eqP; rewrite eq_le (andP (aer_tent_size y).1).1 andbT leNgt.
  by apply/negP.
by apply/eqP; rewrite eq_le pos andbT; move: height; rewrite zero expr0n (negbTE (lt0n_neq0 jp)) mulr0.
Qed.

(** Source for [aer_tent_small_witness]: blueprint ce:weights,
    eq:ce:witness. All witnesses used on the current ball have
    scale less than e times its radius. *)
Theorem aer_tent_small_witness (A e : R) :
  0 < A -> 0 < e -> exists d, 0 < d /\
  forall r, 0 < r <= d -> forall y, N y <= A*r -> 0 < t y ->
  exists x ell, [ /\ F (x,ell), 0 < ell <= 1, N (x-y) < ell,
    t y/2 < ell-N (x-y) & ell < e*r ].
Proof.
move=> ap ep.
have [_ small _ _] := limits.
have [d [dp near]] := small 1 (e/A) (andb_true_intro (conj ler01 k1)) (divr_gt0 ep ap).
exists (d/A); split; first by rewrite divr_gt0.
move=> r /andP[rp rd] y yr pos.
have [x [ell [fx high]]] := aer_tent_witness ler01 bound pos.
have half : 0 < t y/2 by rewrite divr_gt0.
have hit : N (x-y) < ell by rewrite -subr_gt0; exact (lt_trans half high).
have size : 0 < ell <= 1 by rewrite (le_lt_trans (inner_norm_nonnegative hB _) hit) (bound fx).
exists x, ell; split=> //.
have rr : 0 < A*r <= d by rewrite (mulr_gt0 ap rp) /= mulrC -ler_pdivlMr.
have loc : N (x-y) <= 1*ell by rewrite mul1r ltW.
by have h := near _ rr x ell y fx yr loc; rewrite mulrA divfK ?(gt_eqF ap) // in h.
Qed.

(** Source for [aer_tent_witness_power]: blueprint ce:weights,
    following eq:ce:witness. Pass from the power of t to that of
    the failed scale, with a constant depending on the exponent. *)
Lemma aer_tent_witness_power (x y : X) (ell a C : R) (j : nat) :
  t y/2 < ell-N (x-y) -> 0 <= C -> a <= C*(t y)^+j ->
  a <= (C*2^+j)*ell^+j.
Proof.
move=> near cp high.
have le : t y <= 2*ell.
  have nx := inner_norm_nonnegative hB (x-y).
  apply: ltW; rewrite mulrC -ltr_pdivrMr //.
  apply: (lt_le_trans near); by rewrite lerBlDr; exact (ler_wpDr nx (lexx _)).
have pos := (andP (aer_tent_size y).1).1.
rewrite -mulrA -exprMn.
exact (le_trans high (ler_wpM2l cp (lerXn2r j pos (le_trans pos le) le))).
Qed.

End TentGeometry.
