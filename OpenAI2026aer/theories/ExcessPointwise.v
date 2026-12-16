(** OpenAI (2026), Section 5.3.
    A common error in the height derivative and the flux.
    The two summands from stationarity have zero integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From OpenAI2026aer Require Import ExcessGeometric ExcessGeometricTotal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessPointwise.
Variable R : realType.
Variables (m n : nat) (s g a j e b t w B d c : R).
Local Notation U := (aer_excess_geometric_budget s g a e b t).
Local Notation K := (@aer_excess_geometric_constant R n).
Local Notation J := (s^+2*(g*j)).
Local Notation M := (2*d*(g*a)+d*s^+2*(b*e)).
Local Notation cost := (s^+2*w).
Local Notation cutoff := ((m%:R+n%:R+2)*s^+2*t).

(** Source for [aer_excess_multiplier_error]: blueprint
    eq:ex:moment-derivative and eq:ex:radial-bound.
    The coefficient B comes from the chart, c measures
    the deviation from a quadratic near a well, and d
    measures the clipping error on the Gaussian body. *)
Definition aer_excess_multiplier_error :=
  M + 2*c*J + (11*n%:R+2)*cost + K*B*U + cutoff.

Local Notation price := aer_excess_multiplier_error.
Variables (r p h z x y f v i k : R).
Local Notation far := (10*s^+2*(g*z)).
Local Notation core := (g*a*(r-j)+s^+2*g*h).
Local Notation trace0 := (2*c*J+far+10*n%:R*cost).

(** Source for [aer_excess_pointwise]: blueprint
    eq:ex:moment-derivative and eq:pk:flux-lower.
    Multiplication by four times a positive coefficient and
    [aer_excess_flux_radial] give the radial estimate. *)
Theorem aer_excess_pointwise :
    0 <= M -> 0 <= cost ->
    g*a*(r-j)+g* p <= M+(n%:R+2)*cost ->
    `|s^+2*g*h-2*J| <= trace0 ->
    `|x+(y+s^+2*v)-core| <= cutoff ->
    `|s^+2*v-(s^+2*(g*h)-2*s^+2*f)| <= cutoff ->
    `|i|+s^+2* `|k| <= K*B*U ->
    x+g* p+((y+i)+s^+2*(v+k)) <= 2*J+far+price /\
    2*J <= 2*s^+2*f+s^+2*(v+k)+far+price.
Proof.
move=> mn wn body error pair flux chart.
rewrite ler_norml in error; have /andP[lo hi] := error.
split.
- have le := @aer_excess_pair_bound R s x y v i k (g* p) core (K*B*U) cutoff
    pair chart.
  apply: (le_trans le).
  have h0 : s^+2*g*h <= 2*J+trace0 by lra.
  have eqn : core+g* p = g*a*(r-j)+g* p+s^+2*g*h by ring.
  rewrite eqn.
  apply: (le_trans (lerD (lerD body h0) (lexx _))).
  by rewrite /aer_excess_multiplier_error le_eqVlt; apply/orP; left; apply/eqP; ring.
have pay := @aer_excess_flux_bound R s f v k (g*h) cutoff flux.
have charge := le_trans
  (ltac:(by rewrite lerDr normr_ge0) : s^+2* `|k| <= `|i|+s^+2* `|k|) chart.
rewrite [s^+2*(g*h)]mulrA in pay.
have la : 2*J <= s^+2*g*h+trace0 by lra.
apply: (le_trans la).
apply: (le_trans (lerD pay (lexx _))).
have paid := lerD mn (mulr_ge0 (addr_ge0 (ler0n R n) (ler0n R 2)) wn).
have add := lerD charge paid.
have le := lerD (lexx (2*s^+2*f+s^+2*(v+k)+cutoff+trace0)) add.
apply: (le_trans _ (le_trans le _)).
- by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
by rewrite /aer_excess_multiplier_error le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_excess_multiplier_error_split]: blueprint
    eq:ex:moment-derivative. Put the coefficient of the
    moment and the two weighted energy coefficients in evidence. *)
Lemma aer_excess_multiplier_error_split :
    price = (2*d+K*B)*(g*a)+(d+K*B)*(s^+2*(b*e))+2*c*J+
      (11*n%:R+2)*cost+K*B*(s^+2*(t*(1+e)))+cutoff.
Proof.
by rewrite /aer_excess_multiplier_error /aer_excess_geometric_budget; ring.
Qed.
End ExcessPointwise.
