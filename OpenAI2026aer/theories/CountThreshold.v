(** OpenAI (2026), Lemma 2.5. The choice of the energy
    threshold before the count and the measures are given. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CountThreshold.
Variable R : realType.

(** Source for [aer_count_threshold]: blueprint lt:scalar.
    A strict bound remains valid for zero energy and at the
    upper endpoint of the allowed interval. *)
Lemma aer_count_threshold (c r : R) :
  0 < r -> exists t : R, 0 < t /\ forall e, 0 <= e -> e <= t -> c*e < r.
Proof.
move=> rp.
have cp : 0 < `|c|+1 by move: (normr_ge0 c); lra.
exists (r / (`|c|+1)); split; first exact (divr_gt0 rp cp).
move=> e en et.
apply: (le_lt_trans (ler_wpM2r en (ler_norm c))).
apply: (le_lt_trans (ler_wpM2l (normr_ge0 c) et)).
rewrite mulrCA.
by rewrite -{2}(mulr1 r) ltr_pM2l // ltr_pdivrMr // mul1r ltrDl.
Qed.

(** Source for [aer_count_volume_threshold]: blueprint eq:lt:count-exception.
    W is the fixed Lebesgue volume. The reference volume w
    has a fixed positive lower bound w0. *)
Lemma aer_count_volume_threshold (A B W w0 d : R) :
  0 < W -> 0 < w0 -> 0 < d ->
  exists t : R, 0 < t /\ forall e w, 0 <= e -> e <= t -> w0 <= w ->
    16*(B*e) < W /\ A*(2*(B*e)) <= d*w.
Proof.
move=> wp wp0 dp.
have [r [rp small]] := aer_count_threshold (16*B) wp.
have [s [sp low]] := aer_count_threshold (A*2*B) (mulr_gt0 dp wp0).
exists (Num.min r s); split; first by rewrite lt_min rp.
move=> e w en; rewrite le_min=> /andP [er es] le; split.
- by rewrite mulrA; exact (small e en er).
by rewrite !mulrA; exact (le_trans (ltW (low e en es)) (ler_wpM2l (ltW dp) le)).
Qed.

(** Source for [aer_count_test_threshold]: blueprint lt:scalar.
    Only the criterion using the normalised mass test
    needs this further decrease. *)
Lemma aer_count_test_threshold (B G M t : R) :
  0 < t -> exists u : R, 0 < u /\ u <= t /\
    forall e, 0 <= e -> e <= u -> G*e + B*e*M <= 1/4.
Proof.
move=> tp.
have rp : (0:R) < 1/4 by lra.
have [r [hr small]] := aer_count_threshold (G+B*M) rp.
exists (Num.min t r); split; first by rewrite lt_min tp.
split; first by rewrite ge_min lexx.
move=> e en; rewrite le_min=> /andP [_ er].
by rewrite mulrAC -mulrDl; exact (ltW (small e en er)).
Qed.
End CountThreshold.
