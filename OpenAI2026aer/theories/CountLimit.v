(** OpenAI (2026), Lemma 2.5. Remove the regularisation of
    a test with a uniform Lipschitz bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CountLimit.
Variable R : realType.

(** Source for [aer_count_limit_error]: blueprint lt:scalar.
    Keep the mass of the smoothing function on both sides
    of the estimate. *)
Lemma aer_count_limit_error (p q u v c b M a d X Y : R) :
  0 < a -> `|p-a*u| <= d*a*X -> `|q-a*v| <= d*a*Y ->
  `|p-c*q| <= b*(M*a) ->
  `|u-c*v| <= b*M + d*(X+`|c|*Y).
Proof.
move=> ap one two three.
have rem := ler_wpM2l (normr_ge0 c) two.
rewrite -normrM in rem.
rewrite -(ler_pM2r ap) -{1}(ger0_norm (ltW ap)) -normrM.
rewrite (_ : (u-c*v)*a = (p-c*q) + ((a*u-p)+c*(q-a*v))); last by ring.
apply: (le_trans (ler_normD _ _)).
rewrite distrC in one.
apply: (le_trans (lerD three (le_trans (ler_normD _ _) (lerD one rem)))).
by rewrite (_ : b*(M*a)+(d*a*X+`|c|*(d*a*Y)) = (b*M+d*(X+`|c|*Y))*a) //; ring.
Qed.

(** Source for [aer_count_limit]: blueprint lt:scalar.
    The total count and the absolute value of the centre occur
    only in the error tending to zero. *)
Lemma aer_count_limit (u v c b M a X Y : R) :
  0 < a ->
  (forall d : R, 0 < d -> exists p q,
    [ /\ `|p-a*u| <= d*a*X, `|q-a*v| <= d*a*Y & `|p-c*q| <= b*(M*a) ]) ->
  `|u-c*v| <= b*M.
Proof.
move=> ap approx.
pose L := X+`|c|*Y.
apply/ler_addgt0Pr=> e ep.
have lp : 0 < 1+`|L| by apply: lt_le_trans (_ : 1 <= _); rewrite ?ltr01 ?lerDl ?normr_ge0.
pose d := e / (1+`|L|).
have dp : 0 < d := divr_gt0 ep lp.
have [p [q [one two three]]] := approx d dp.
apply: (le_trans (aer_count_limit_error ap one two three)); rewrite lerD2l.
have le : L <= 1+`|L| by apply: (le_trans (ler_norm _)); rewrite lerDr ler01.
by move: (ler_wpM2l (ltW dp) le); rewrite /d divfK ?(gt_eqF lp).
Qed.
End CountLimit.
