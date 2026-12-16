(** OpenAI (2026), Lemma 7.2. The absolute error in the radial inequalities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From OpenAI2026aer Require Import NormalError HorizontalError FailureMoments.
From OpenAI2026aer Require Import FailureRadialPayment FailureRadialDivision.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialScalar.
Variable R : realType.

(** Source for [aer_failure_radial_combine]: blueprint eq:ce:limitidentities.
    The upper estimate for the height derivative requires
    twice the error in replacing the flux by the tilt. *)
Lemma aer_failure_radial_combine (M N F x y z t p q w : R) :
  `|N-F| <= x -> M <= 2*F+y+z+t -> x <= p*w -> y+z+t <= q*w ->
  M <= 2*N+(2* p+q)*w.
Proof.
rewrite ler_norml=> /andP[lo _] bound xp yq.
by rewrite [(2* p+q)*w]mulrDl -[2* p*w]mulrA; lra.
Qed.

Variables (m n : nat) (k C A V a : R).
Local Notation lc := (aer_trace_coefficient (m%:R:R) k).
Local Notation hc := (@aer_horizontal_constant R m k).
Local Notation B := (1+k^+2).
Local Notation ec := (@aer_horizontal_tilt_coefficient R m k B).
Local Notation tc := (26*k+4*k^+2).
Local Notation cost := (3*k*Num.sqrt (m%:R:R)).
Local Notation pc := ((n%:R+8)*k^+2).
Local Notation ce := (4*k*B+(hc+B)).
Local Notation cs := (C*V+a^-1).
Local Notation cn := (lc*V+2*k*A).
Local Notation cx := (pc*A+hc*V+ce*A+cost*(32*A+8*V)).
Local Notation ch := (m%:R*tc*(8*V)+(6*k+k^+2)*(48*V)+192*A).
Variables (eps : R).
Local Notation T := (fun b ell : R => V*(b^+2* ell^+2)* ell^+m).
Local Notation outer := (fun b ell : R => A*b^+2* ell^+m).

(** Source for [aer_failure_radial_rule]: blueprint eq:ce:limitidentities.
    The same two bounds apply throughout the interval of radii. *)
Definition aer_failure_radial_rule (e u : R) :=
  forall b ell r d : R, 0 < b -> 0 < ell <= u -> a* ell <= r <= ell ->
  0 <= d <= u -> forall H J N L U R0 F A0 dA : R,
  0 <= H -> 0 <= J -> 0 <= N -> 0 <= L -> 0 <= R0 ->
  F^+2 <= R0*H -> `|N-F| <= lc*L+2*k*(d*r)*N ->
  N <= r^+2*U -> R0 <= 32*r^+2*U ->
  J-m%:R*H <= 2*F+m%:R*tc*r*H+(6*k*d*r+(k*r)^+2)*J+192*d^+2*r^+2*U ->
  H <= 8*T b ell -> J <= 48*T b ell -> L <= r^+2*T b ell ->
  U <= outer b ell ->
  2*A0 <= N+C*L+(r^+2/a)*(e*b^+2* ell^+m) ->
  2*A0-N+R0-(pc*r^+4*outer b ell+hc*L+ec d r*N+cost*r*Num.sqrt (R0*H)) <= dA ->
  @aer_failure_moments R m%:R (eps*(b^+2* ell^+2))
    (A0/r^+m) (H/r^+m) (N/r^+m) (R0/r^+m) (dA/r^+m) ((J-m%:R*H)/r^+m).

(** Source for [aer_failure_radial_scalar]: blueprint eq:ce:limitidentities.
    Choose the smallness threshold before the fitting scale
    and the radius. The allowed error after division is
    independent of the radius in the specified interval. *)
Theorem aer_failure_radial_scalar :
  1 <= k -> 0 < C -> 1 <= A -> 0 <= V -> 0 < a <= 1 -> 0 < eps ->
  exists e u : R, 0 < e /\ 0 < u /\
  aer_failure_radial_rule e u.
Proof.
move=> k1 cp a1 vn /andP[ap _] pos.
have kn := le_trans ler01 k1.
have an := le_trans ler01 a1.
have [u [up [small1 small2 small3 small4]]] :=
  @aer_failure_radial_small R m a eps cs cn cx (2*cn+ch) ap pos.
exists u,u; split; first exact (andP up).1.
split; first exact (andP up).1.
move=> b ell r d bp ep rr dd H J N L U R0 F A0 dA hn jn nn ln rn
  sq norm home radial deriv high highest ref raw sign horiz.
have lp := (andP ep).1.
have rp := lt_le_trans (mulr_gt0 ap lp) (andP rr).1.
rewrite -[V*_ * ell^+m]mulrA in high highest ref.
have [pay1 pay2 pay3 pay4] := @aer_failure_radial_payment R m n k C A V a
  u b ell r d kn cp an vn ap up ep rr dd H J N L U R0 hn jn nn rn
  home radial high highest ref raw.
have scale (x : R) (ok : x*u <= eps*a^+m) :
    x*(u*(b^+2* ell^+2* ell^+m)) <= eps*(b^+2* ell^+2)*r^+m.
  rewrite [leLHS]mulrA.
  exact (@aer_failure_radial_volume R m a eps x u b ell r ap pos lp (andP rr).1 ok).
have s1 := scale _ small1; have s2 := scale _ small2.
have s3 := scale _ small3; have s4 := scale _ small4.
apply: (@aer_failure_radial_divide R _ _ _ _ _ _ _ F _ _
  (ler0n R m) (exprn_gt0 m rp) hn nn rn jn sq).
- rewrite -addrA in sign; exact (le_trans sign (lerD (lexx _) (le_trans pay1 s1))).
- rewrite -lerBlDl.
  exact (le_trans (ler_norm _) (le_trans norm (le_trans pay2 s2))).
- apply: le_trans _ horiz.
  by rewrite lerD2l lerN2; exact (le_trans pay3 s3).
exact (le_trans (aer_failure_radial_combine norm deriv pay2 pay4) (lerD (lexx _) s4)).
Qed.
End FailureRadialScalar.
