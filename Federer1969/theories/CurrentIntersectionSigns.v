(** Federer (1969), 4.3.20, pp. 460 and 463. Convert the
    codimension signs of the original intersection to natural
    exponents using parity. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section CurrentIntersectionSigns.
Variable R : realType.
Local Notation sign := (fun k : nat => (-1:R)^+k).

(** Source for [current_intersection_swap_sign]: the two
    orientations of the diagonal equation in Federer 4.3.20,
    p. 460. Tensor interchange contributes kl and reversing
    subtraction contributes n. *)
Lemma current_intersection_swap_sign n k l :
  sign ((n+k) * l) * sign (k * l) * sign n * sign ((n+l) * k) = sign ((n+k) * (n+l)).
Proof.
rewrite -!exprD -[LHS]signr_odd -[RHS]signr_odd.
rewrite !oddD !oddM !oddD.
by case: (odd n); case: (odd k); case: (odd l).
Qed.

(** Source for [current_intersection_boundary_first_sign]: the
    coefficient of (dS) intersect T in Federer 4.3.20, p. 460. *)
Lemma current_intersection_boundary_first_sign n k l :
  sign n * sign ((n+k.+1) * l) = sign (n+l) * sign ((n+k) * l).
Proof.
rewrite -!exprD -[LHS]signr_odd -[RHS]signr_odd.
rewrite !oddD !oddM !oddD oddS.
by case: (odd n); case: (odd k); case: (odd l).
Qed.

(** Source for [current_intersection_boundary_second_sign]: the
    coefficient of S intersect (dT) in Federer 4.3.20, p. 460. *)
Lemma current_intersection_boundary_second_sign n k l :
  sign n * sign ((n+k) * l.+1) * sign k = sign ((n+k) * l).
Proof.
rewrite -!exprD -[LHS]signr_odd -[RHS]signr_odd.
rewrite !oddD !oddM !oddD oddS.
by case: (odd n); case: (odd k); case: (odd l).
Qed.

(** Source for [current_intersection_kronecker_sign]: the
    intersection sign in total degree n equals the sign (-1)^l
    in the Kronecker index of Federer 4.3.20, p. 463. *)
Lemma current_intersection_kronecker_sign k l :
  sign (((k+l)+k) * l) = sign l.
Proof.
rewrite -[LHS]signr_odd -[RHS]signr_odd !oddM !oddD.
by case: (odd k); case: (odd l).
Qed.
End CurrentIntersectionSigns.
