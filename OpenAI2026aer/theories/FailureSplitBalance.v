(** OpenAI (2026), Lemma 7.2. A strict comparison of the two height averages. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From OpenAI2026aer Require Import FailureSplitPrices.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitBalance.
Variables (R : realType) (m l : nat).
Variables (C0 k C1 C2 D v A V d1 : R).
Local Notation cost := (2*64^+m*32 : R).
Local Notation loss := (C0*(4*V+1)*4^+m).
Local Notation price B := (l%:R*(C0+1)*B*C0).
Variables (gamma delta B u ell b : R).
Local Notation r := (delta*ell).
Local Notation t := (gamma*b*ell).
Local Notation d := (D*b^+2).
Local Notation h := (C0*b).
Local Notation amount := (v/32*b^+2*ell^+2*r^+m).
Local Notation scale := (@aer_failure_split_scale R m l C0 k D v A d1 delta B u).
Local Notation area := (A*(4*delta)^+m/2/2^+m/(2*64^+m)).
Local Notation root X := (X*(4*r)*Num.sqrt d).
Variables (e : nat).
Hypotheses (cp : 0 < C0) (kn : 0 <= k) (dp : 0 < D) (vp : 0 < v)
  (ap : 0 < A) (gamma0 : 0 < gamma <= 1) (delta0 : 0 < delta <= 1)
  (diameter : loss*gamma <= v/32)
  (mesh : 128*delta*(1+1) <= 1/512)
  (first : C1*4*Num.sqrt D*delta <= gamma)
  (second : C2*4*Num.sqrt D*delta <= gamma)
  (start : scale) (ep : 0 < ell <= u) (bp : 0 < b <= u).

(** Source for [aer_failure_split_reference]: blueprint ce:failed.
    The mass estimate in the configuration gives an
    upper bound independent of the chosen mesh. *)
Lemma aer_failure_split_reference (Q : nat) (top w v0 : R) :
    d <= 1 -> v0 <= top*(4*r)^+m ->
    w <= d*(4*r/2)^+m+Q%:R*v0 ->
    w <= (1+Q%:R*top)*(4*r)^+m.
Proof.
move=> light volume size0.
have rp := mulr_gt0 (andP delta0).1 (andP ep).1.
have sp := mulr_gt0 (ltr0n R 4) rp.
apply: (le_trans size0).
rewrite [(1+Q%:R*top)*_]mulrDl mul1r -[Q%:R*top*_]mulrA.
apply: lerD; last exact (ler_wpM2l (ler0n R Q) volume).
have sn := ltW (divr_gt0 sp (ltr0n R 2)).
apply: (le_trans (ler_piMl (exprn_ge0 m sn) light)).
by apply: (lerXn2r m sn (ltW sp)); lra.
Qed.

(** Source for [aer_failure_split_fit_price]: blueprint eq:ce:moment.
    The moment of the fit gains one factor b compared
    with the square of the height. *)
Lemma aer_failure_split_fit_price (x : R) :
    0 < B -> x <= h*ell+t -> t <= b*ell ->
    l%:R*(x*(B*(C0*b^+2*ell*ell^+m))) <= amount.
Proof.
move=> gp cap small.
have bn := ltW (andP bp).1; have en := ltW (andP ep).1.
have xn : x <= (C0+1)*b*ell.
  by rewrite [(C0+1)*b]mulrDl mul1r mulrDl; exact (le_trans cap (lerD (lexx _) small)).
have fn : 0 <= B*(C0*b^+2*ell*ell^+m).
  by rewrite !mulr_ge0 ?sqr_ge0 ?exprn_ge0 ?(ltW cp) ?(ltW gp).
apply: (le_trans (ler_wpM2l (ler0n R l) (ler_wpM2r fn xn))).
have pn : 0 <= price B by rewrite !mulr_ge0 ?ler0n ?addr_ge0 ?(ltW cp) ?(ltW gp) ?ler01.
have low := le_trans (ler_wpM2l pn (andP bp).2) (aer_failure_split_test_price start).
have small0 := ler_wpM2r (mulr_ge0 (mulr_ge0 (sqr_ge0 b) (sqr_ge0 ell))
  (exprn_ge0 m en)) low.
have eqn : l%:R*((C0+1)*b*ell*(B*(C0*b^+2*ell*ell^+m))) =
    price B*b*(b^+2*ell^+2*ell^+m) by ring.
rewrite eqn; apply: (le_trans small0).
by rewrite [r^+m]exprMn le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_failure_split_moment_price]: blueprint
    eq:lt:config-moment and ce:failed. The price is uniform
    in the cell radius after division by its volume. *)
Lemma aer_failure_split_moment_price (w : R) :
    w <= V*(4*r)^+m -> h*ell*(4*t*w+t*(4*r)^+m) <= amount.
Proof.
move=> high.
have rp := mulr_gt0 (andP delta0).1 (andP ep).1.
have bn := ltW (andP bp).1; have en := ltW (andP ep).1.
have hp : 0 <= h*ell by rewrite !mulr_ge0 ?(ltW cp).
have tn : 0 <= 4*t by rewrite !mulr_ge0 ?ler0n ?(ltW (andP gamma0).1).
apply: (le_trans (ler_wpM2l hp (lerD (ler_wpM2l tn high) (lexx _)))).
have eqn : h*ell*(4*t*(V*(4*r)^+m)+t*(4*r)^+m) =
    loss*gamma*(b^+2*ell^+2*r^+m).
  by rewrite [(4*r)^+m]exprMn; ring.
rewrite eqn.
have low := ler_wpM2r (mulr_ge0 (mulr_ge0 (sqr_ge0 b) (sqr_ge0 ell))
  (ltW (exprn_gt0 m rp))) diameter.
by apply: (le_trans low); rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_failure_split_balance]: blueprint ce:failed.
    The lower height bound excludes the case of one
    cluster in the configuration. *)
Theorem aer_failure_split_balance (x w : R) :
    0 < B -> x <= h*ell+C1*(4*r)*Num.sqrt d ->
    C1*(4*r)*Num.sqrt d <= t -> t <= b*ell -> w <= V*(4*r)^+m ->
    2*(l%:R*(x*(B*(C0*b^+2*ell*ell^+m)))+
      h*ell*(4*t*w+t*(4*r)^+m)) < v/4*b^+2*ell^+2*r^+m.
Proof.
move=> pp cap small paid size0.
have first0 := aer_failure_split_fit_price pp (le_trans cap (lerD (lexx _) small)) paid.
have second0 := aer_failure_split_moment_price size0.
apply: (le_lt_trans (ler_wpM2l (ler0n R 2) (lerD first0 second0))).
have rp := mulr_gt0 (andP delta0).1 (andP ep).1.
have ap0 := mulr_gt0 (mulr_gt0 (mulr_gt0 (divr_gt0 vp (ltr0n R 32))
  (exprn_gt0 2 (andP bp).1)) (exprn_gt0 2 (andP ep).1)) (exprn_gt0 m rp).
have eqn : v/4*b^+2*ell^+2*r^+m = 8*amount by field.
by rewrite eqn; lra.
Qed.
End FailureSplitBalance.
