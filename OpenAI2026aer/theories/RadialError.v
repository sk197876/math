(** OpenAI (2026), Lemma 2.4. Error estimates for the finite
    linear combinations of closed ball masses. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section RadialError.
Variable R : realType.

(** Source for [aer_ball_sum_error]: blueprint lt:potential.
    The tolerance in the density comparison may depend on the
    sum of the absolute values of the coefficients. *)
Lemma aer_ball_sum_error (I : finType) (c u w : I -> R) (b e0 e1 V : R) :
  0 <= e1 -> 0 <= V -> (1 + \sum_i `|c i|) * e1 <= e0 ->
  (forall i, `|u i - b * w i| <= e1 * V) ->
  `|(\sum_i c i * u i) - b * (\sum_i c i * w i)| <= e0 * V.
Proof.
move=> e1n vn tol err.
rewrite mulr_sumr -sumrB.
apply: (le_trans (ler_norm_sum _ _ _)).
apply: le_trans (_ : (\sum_i `|c i| * (e1 * V)) <= _).
- apply: ler_sum=> i _; rewrite (mulrCA b) -mulrBr normrM.
  exact (ler_wpM2l (normr_ge0 _) (err i)).
rewrite -mulr_suml mulrA.
apply: (ler_wpM2r vn); apply: (le_trans _ tol).
by apply: (ler_wpM2r e1n); rewrite lerDr ler01.
Qed.

(** Source for [aer_smoothing_error]: blueprint lt:potential.
    Compare the approximation errors for the two measures on the
    ball of radius twice the scale and cancel the volume factor. *)
Lemma aer_smoothing_error (u a b p q e0 e1 t s d M : R) :
  0 < s -> 0 < d -> 0 <= b -> 0 < e0 -> e1 <= 1 ->
  (2*b+3) * d * e0 = t ->
  `|M - b * (d*s)| <= e1 * (d*s) ->
  `|s * u - p| <= e0 * M -> `|p - b * q| <= e0 * (d*s) ->
  `|s * a - q| <= e0 * (d*s) ->
  `|u - b*a| < t.
Proof.
move=> sp dp bn ep e1b te mass one two three.
have vp := mulr_gt0 dp sp.
have mb : M <= (b+1)*(d*s).
  move: (le_trans (ler_norm _) (le_trans mass (ler_wpM2r (ltW vp) e1b))).
  by rewrite mul1r mulrDl mul1r; lra.
have first := le_trans one (ler_wpM2l (ltW ep) mb).
have third := ler_wpM2l bn three.
rewrite -{1}(ger0_norm bn) in third.
rewrite -normrM in third.
rewrite -(ltr_pM2l sp) -{1}(ger0_norm (ltW sp)) -normrM.
rewrite (_ : s*(u-b*a) = (s*u-p)+(p-b*q) - b*(s*a-q)); last by ring.
apply: (le_lt_trans (ler_normD _ _)); rewrite normrN.
apply: (le_lt_trans (lerD (le_trans (ler_normD _ _) (lerD first two)) third)).
rewrite -te.
have : 0 < e0 * (d*s) := mulr_gt0 ep vp.
by nra.
Qed.

End RadialError.
