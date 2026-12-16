(** OpenAI (2026), Lemma 8.2, blueprint in:new-variables and
    in:frequency. Taylor's estimate for the radial cut-offs, including
    points on the moving boundary. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section RadialKernel.
Variable R : realType.

(** Source for [aer_power_remainder]: blueprint in:frequency,
    differentiation in eq:in:horizontalidentity and eq:in:heightidentity.
    Multiplication by the next factor gives an exact recursion for
    the first order remainder. *)
Lemma aer_power_remainder (x y : R) (k : nat) :
  0 <= x <= 1 -> 0 <= y <= 1 ->
  0 <= y^+k.+1 - x^+k.+1 - k.+1%:R*x^+k*(y-x)
    <= (k.+1%:R)^+2 * (y-x)^+2.
Proof.
move=> /andP[x0 x1] /andP[y0 y1].
elim: k => [|k ih].
- by rewrite !expr1 expr0 !mul1r subrr expr1n mul1r lexx sqr_ge0.
pose a : R := k.+1%:R.
have a0 : 0 <= a by rewrite /a ler0n.
have lower := mulr_ge0 y0 (andP ih).1.
have upper := ler_pM y0 (andP ih).1 y1 (andP ih).2.
rewrite mul1r in upper.
have term0 := mulr_ge0 (mulr_ge0 a0 (exprn_ge0 k x0)) (sqr_ge0 (y-x)).
have small := ler_wpM2r (sqr_ge0 (y-x)) (ler_wpM2l a0 (exprn_ile1 k x0 x1)).
rewrite mulr1 in small.
have equal :
  y^+k.+2 - x^+k.+2 - k.+2%:R*x^+k.+1*(y-x) =
    y*(y^+k.+1 - x^+k.+1 - a*x^+k*(y-x)) + a*x^+k*(y-x)^+2.
  by rewrite /a [k.+2%:R]mulrSr !exprS; ring.
rewrite equal; apply/andP; split; first exact: addr_ge0 lower term0.
apply: le_trans (lerD upper small) _; rewrite -mulrDl.
apply: ler_wpM2r; first exact: sqr_ge0.
rewrite [k.+2%:R]mulrSr /a !expr2; have : 0 <= (k.+1%:R:R) by rewrite ler0n.
nra.
Qed.

(** Source for [aer_positive_power_remainder]: blueprint in:frequency.
    The boundary contributes no first order term for exponents at least
    two, even when the increment crosses the boundary. *)
Lemma aer_positive_power_remainder (x y : R) (k : nat) :
  x <= 1 -> y <= 1 ->
  0 <= (Num.max 0 y)^+k.+2 - (Num.max 0 x)^+k.+2
           - k.+2%:R*(Num.max 0 x)^+k.+1*(y-x)
   <= (k.+2%:R)^+2 * (y-x)^+2.
Proof.
move=> x1 y1.
pose p : R := k.+2%:R.
have p1 : 1 <= p by rewrite /p ler1n.
have p0 := le_trans ler01 p1.
have pp : p <= p^+2 by rewrite expr2; nra.
have big := ler_wpM2r (sqr_ge0 (y-x)) (le_trans p1 pp).
rewrite mul1r in big.
case: (leP 0 x)=> x0; last first.
- rewrite !expr0n /= mulr0 mul0r !subr0.
  case: (leP 0 y)=> y0; last first.
  + by rewrite expr0n /= lexx; exact: le_trans (sqr_ge0 _) big.
  rewrite exprn_ge0 //=.
  have low : y^+2 <= (y-x)^+2 by rewrite !expr2; nra.
  apply: le_trans _ (le_trans low big).
  have := ler_wpM2l (sqr_ge0 y) (exprn_ile1 k y0 y1).
  by rewrite -exprD mulr1 add2n.
case: (leP 0 y)=> y0.
- exact: (@aer_power_remainder x y k.+1 (andb_true_intro (conj x0 x1))
    (andb_true_intro (conj y0 y1))).
rewrite expr0n /=.
have delta : 0 <= x-y by lra.
have lt : x <= x-y by lra.
have one := ler_wpM2r delta p1; rewrite mul1r in one.
have power := exprn_ge0 k.+1 x0.
have xpow : x^+k.+1 <= x.
  by rewrite exprS -[leRHS]mulr1 ler_wpM2l // exprn_ile1.
have eqn : 0 - x^+k.+2 - p*x^+k.+1*(y-x) = x^+k.+1*(p*(x-y)-x).
  by rewrite [x^+k.+2]exprS; ring.
rewrite eqn; apply/andP; split.
- by apply: mulr_ge0 power _; lra.
have less : p*(x-y)-x <= p*(x-y) by lra.
apply: le_trans (ler_wpM2l power less) _.
have step := ler_pM power (mulr_ge0 p0 delta) (le_trans xpow lt)
  (ler_wpM2r delta pp).
have flip : (x-y)*(p^+2*(x-y)) = p^+2*(y-x)^+2 by ring.
by rewrite flip in step.
Qed.
(** Source for [aer_radial_kernel]: blueprint in:new-variables.
    Here u = 1/r squared and t = rho squared. The exponent k gives
    phi, and the preceding exponent gives psi divided by 2k. *)
Definition aer_radial_kernel (k : nat) (u t : R) :=
  (Num.max 0 (1-t*u))^+k.

(** Source for [aer_radial_rate]: blueprint in:frequency,
    eq:in:horizontalidentity. This is the negative derivative with
    respect to u. *)
Definition aer_radial_rate (k : nat) (u t : R) :=
  k%:R * t * aer_radial_kernel k.-1 u t.

(** Source for [aer_radial_remainder]: blueprint in:frequency.
    The estimate is uniform over the whole tube. Outside t ≤ 2/u both
    kernels and the derivative vanish. *)
Theorem aer_radial_remainder (k : nat) (u t z : R) :
  (2 <= k)%N -> 0 < u -> 0 <= t -> `|z| < u/2 ->
  0 <= aer_radial_kernel k (u+z) t - aer_radial_kernel k u t
    + z*aer_radial_rate k u t <= (k%:R*(2/u))^+2*z^+2.
Proof.
case: k=> [|[|k]] //= _ u0 t0.
rewrite ltr_norml=> /andP[lo hi].
have size : u/2 <= u+z by lra.
have step : 0 < u+z by lra.
rewrite /aer_radial_rate /aer_radial_kernel /=.
case: (leP t (2/u))=> small.
- have x1 : 1-t*u <= 1 by nra.
  have y1 : 1-t*(u+z) <= 1 by nra.
  have [low high] := andP (aer_positive_power_remainder k x1 y1).
  have diff : 1-t*(u+z)-(1-t*u) = -(t*z) by ring.
  rewrite diff mulrN opprK in low high.
  rewrite sqrrN in high.
  have equal : k.+2%:R * (Num.max 0 (1-t*u))^+k.+1 * (t*z) =
      z*(k.+2%:R*t*(Num.max 0 (1-t*u))^+k.+1) by ring.
  rewrite equal in low high.
  rewrite low /=; apply: le_trans high _.
  rewrite [(t*z)^+2]exprMn [(k.+2%:R*(2/u))^+2]exprMn (mulrA _ (t^+2)).
  apply: ler_wpM2r; first exact: sqr_ge0.
  apply: ler_wpM2l; first exact: sqr_ge0.
  exact: (lerXn2r 2 t0 (le_trans t0 small) small).
have high : 2 < t*u by move: small; rewrite ltr_pdivrMr.
have growth := ler_wpM2l t0 size.
have first : 1-t*u <= 0 by lra.
have second : 1-t*(u+z) <= 0 by lra.
rewrite (max_l first) (max_l second) !expr0n /= mulr0 mulr0 subrr addr0 lexx /=.
by rewrite mulr_ge0 ?sqr_ge0.
Qed.
End RadialKernel.
