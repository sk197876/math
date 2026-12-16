(** OpenAI (2026), Lemma 4.1. Elementary comparisons of
    finite sums of translates on the one-dimensional lattice.
    The two end terms keep track of the change of index. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps
  RealCurveDerivativeUP RealCurveDerivativeLaws RealDerivativeContinuity
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  ScalarAbsoluteValueCurve FlatPolynomialPositiveDifferential
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound.
From OpenAI2026aer Require Import ContactScalar.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Lattice.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation G := (@aer_contact_scalar R).
Variable l : R.

(** Source for [aer_contact_symmetric]: blueprint ct:new-periodised.
    The symmetric sum at an unclipped scale. *)
Definition aer_contact_symmetric (n : nat) (x s : R) :=
  G x s + \sum_(i < n)
    (G (x + i.+1%:R * l) s + G (x - i.+1%:R * l) s).
Local Notation S := aer_contact_symmetric.

(** Source for [aer_contact_symmetric_zero]: blueprint ct:new-periodised.
    The sum of order zero is the central term. *)
Lemma aer_contact_symmetric_zero x s : S 0 x s = G x s.
Proof. by rewrite /S big_ord0 addr0. Qed.

(** Source for [aer_contact_symmetric_next]: blueprint ct:new-periodised.
    Pass to the next partial sum. *)
Lemma aer_contact_symmetric_next n x s :
    S n.+1 x s = S n x s + G (x+n.+1%:R * l) s + G (x-n.+1%:R * l) s.
Proof. rewrite /S big_ord_recr /=; ring. Qed.

(** Source for [aer_contact_symmetric_even]: blueprint ct:new-periodised.
    Negating x exchanges the positive and negative translates. *)
Lemma aer_contact_symmetric_even n x s : S n (-x) s = S n x s.
Proof.
elim: n=> [|n ih].
- by rewrite !aer_contact_symmetric_zero aer_contact_scalar_even.
rewrite !aer_contact_symmetric_next ih.
have h t : -x+t = -(x-t) by ring.
have g t : -x-t = -(x+t) by ring.
by rewrite h g !aer_contact_scalar_even addrAC.
Qed.

(** Source for [aer_contact_symmetric_shift]: blueprint ct:new-periodised.
    Shift by one period and increase the order by one.
    Exactly two terms remain. *)
Lemma aer_contact_symmetric_shift n x s :
    S n.+1 x s = S n (x+l) s + G (x-n%:R * l) s + G (x-n.+1%:R * l) s.
Proof.
elim: n=> [|n ih].
- rewrite aer_contact_symmetric_next !aer_contact_symmetric_zero
    mul1r mul0r subr0; ring.
rewrite (@aer_contact_symmetric_next n.+1 x s) ih
  (@aer_contact_symmetric_next n (x+l) s).
have h : x+l+n.+1%:R * l = x+n.+2%:R * l by rewrite -[n.+2%:R]natr1; ring.
have g : x+l-n.+1%:R * l = x-n%:R * l by rewrite -natr1; ring.
rewrite h g; ring.
Qed.

Variable s : R.
Hypothesis sp : 0 < s.

(** Source for [aer_contact_symmetric_interlace]: blueprint ct:new-periodised.
    The two positive sums before and after the shift dominate
    one another after increasing the order by one. *)
Lemma aer_contact_symmetric_interlace n x :
    S n (x+l) s <= S n.+1 x s /\ S n x s <= S n.+1 (x+l) s.
Proof.
have up y : S n (y+l) s <= S n.+1 y s.
  rewrite aer_contact_symmetric_shift.
  have h t := @aer_contact_scalar_positive R t s sp.
  have lo := h (y-n%:R * l); have hi := h (y-n.+1%:R * l); by lra.
split; first exact (up x).
have h := up (-(x+l)).
have eq : -(x+l)+l = -x by ring.
by rewrite eq !aer_contact_symmetric_even in h.
Qed.

(** Source for [aer_contact_symmetric_centre]: blueprint ct:new-periodised.
    At the centre the two end terms agree. *)
Lemma aer_contact_symmetric_centre n :
    S n.+1 0 s = S n 0 s + 2 * G (n.+1%:R * l) s.
Proof.
rewrite aer_contact_symmetric_next add0r sub0r aer_contact_scalar_even; ring.
Qed.

Hypothesis lp : 0 < l.

(** Source for [aer_contact_symmetric_difference]: blueprint ct:new-periodised.
    On a fundamental interval shift each summand by at most
    one place in its monotone half of the sum. The accumulated
    error is at most the value at zero. *)
Theorem aer_contact_symmetric_difference n x :
    0 <= x -> x <= l -> `|S n x s - S n 0 s| <= s^-1.
Proof.
move=> xp xl.
have cmp y z := @aer_contact_scalar_order R y z s sp.
have pos y := @aer_contact_scalar_positive R y s sp.
have step j :
    S j 0 s - G 0 s + G (x+j%:R * l) s <= S j x s /\
    S j x s + G (j%:R * l) s <= S j 0 s + G 0 s.
  elim: j=> [|j [lo hi]].
  - rewrite !aer_contact_symmetric_zero mul0r addr0 subrr add0r.
    by split; first exact: lexx; rewrite lerD2r; exact (cmp _ _ (lexx _) xp).
  have jp : 0 <= j%:R * l := mulr_ge0 (ler0n _ _) (ltW lp).
  have eq : j.+1%:R * l = j%:R * l + l by rewrite -natr1 mulrDl mul1r.
  have h1 := cmp (x+j%:R * l) (j.+1%:R * l) (addr_ge0 xp jp)
    (ltac:(by rewrite eq; lra)).
  have h2 := cmp (j.+1%:R * l-x) (j.+1%:R * l)
    (ltac:(by rewrite eq; lra)) (ltac:(by lra)).
  have h3 := cmp (j.+1%:R * l) (x+j.+1%:R * l)
    (ltac:(by rewrite eq; lra)) (ltac:(by lra)).
  have h4 := cmp (j%:R * l) (j.+1%:R * l-x) jp (ltac:(by rewrite eq; lra)).
  rewrite (@aer_contact_symmetric_centre j)
    (@aer_contact_symmetric_next j x s)
    -[x-j.+1%:R * l]opprB aer_contact_scalar_even.
  by split; lra.
have [lo hi] := step n.
have h1 := pos (x+n%:R * l); have h2 := pos (n%:R * l).
rewrite -(@aer_contact_scalar_zero R s) ler_norml.
by apply/andP; split; lra.
Qed.
End Lattice.
