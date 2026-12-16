(** OpenAI (2026), Lemma 2.10. Constants in the normal test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalErrorFactor.
Variables (R : realType) (m n : nat) (c k : R).
Local Notation a := (2 * m%:R*c*k).
Local Notation b := (Num.sqrt (n%:R : R) * Num.sqrt 2 * (2*c)).

(** Source for [aer_normal_constant]: blueprint eq:lt:normal-error.
    The second coefficient comes from the tangent trace.
    The third comes from the change of plane. *)
Definition aer_normal_constant := Num.max (Num.max 1 a) b.

(** Source for [aer_normal_test_error]: blueprint eq:lt:normal-error.
    The two lengths are those of the multiplier and its derivative.
    The last argument is the length of the mean curvature. *)
Definition aer_normal_test_error (l v D r e h : R) :=
  l*D*r*Num.sqrt e + l*v*(h+r+e+Num.sqrt e).

(** Source for [aer_normal_constant_ge1]: blueprint eq:lt:normal-error. *)
Lemma aer_normal_constant_ge1 : 1 <= aer_normal_constant.
Proof. by rewrite /aer_normal_constant !le_max lexx. Qed.

(** Source for [aer_normal_error_bound]: blueprint eq:lt:normal-error.
    The whole change of plane is estimated by the square root
    of the tilt, including the contribution of the tangent block. *)
Lemma aer_normal_error_bound (l v D r e h : R) :
  0 <= l -> 0 <= v -> 0 <= D -> 0 <= r -> 0 <= e -> 0 <= h ->
  Num.sqrt n%:R * (2*c * l*(v+r*D)) * (Num.sqrt 2*Num.sqrt e) +
    m%:R * (l*(c*(2*k*r)*v)) + l*(h*v) <=
    aer_normal_constant * aer_normal_test_error l v D r e h.
Proof.
move=> ln vn dn rn en hn.
pose F := aer_normal_constant.
have fa : a <= F by rewrite /F /aer_normal_constant !le_max lexx orbT.
have fb : b <= F by rewrite /F /aer_normal_constant !le_max lexx orbT.
have f1 : 1 <= F := aer_normal_constant_ge1.
have f0 := le_trans ler01 f1.
have vn0 := mulr_ge0 ln vn.
have first := ler_wpM2r (mulr_ge0 (mulr_ge0 ln (addr_ge0 vn (mulr_ge0 rn dn)))
  (sqrtr_ge0 e)) fb.
have second := ler_wpM2r (mulr_ge0 vn0 rn) fa.
have third := ler_wpM2r (mulr_ge0 vn0 hn) f1.
have last := mulr_ge0 f0 (mulr_ge0 vn0 en).
apply: (le_trans _ (le_trans (lerD (lerD first second) (lerD third last)) _)).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
rewrite /F /aer_normal_test_error.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_normal_gradient_factor]: blueprint eq:lt:height-normal
    and the bound after eq:lt:normal-error. Take t to be an upper
    bound for the distance on the support. *)
Lemma aer_normal_gradient_factor (l d r t : R) :
  0 <= c -> 0 <= k -> 0 <= l -> 0 <= r -> d <= c * l -> r <= t ->
  4*d + 2*k*r <= (4*c+2*k)*(l+t).
Proof.
move=> cn kn ln rn size rt.
have tl : l <= l+t by rewrite lerDl (le_trans rn rt).
have tr : r <= l+t by apply: (le_trans rt); rewrite lerDr.
have h := le_trans (ler_wpM2l (ler0n R 4) size) (ler_wpM2l (ler0n R 4) (ler_wpM2l cn tl)).
apply: (le_trans (lerD h (ler_wpM2l (mulr_ge0 (ler0n R 2) kn) tr))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End NormalErrorFactor.
