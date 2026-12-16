(** OpenAI (2026), Section 5.3.
    Pointwise estimates on the Gaussian body and its complement. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessBody.
Variable R : realType.
Variables (n : nat) (s g a j e u p r h z b w : R).
Local Notation M := (g*a*(r-j)+g* p).
Local Notation H := (s^+2*g*h-2*s^+2*(g*j)).
Local Notation J := (s^+2*(g*j)).
Local Notation cost := (s^+2*w).
Variables d c : R.
Hypotheses (gn : 0 <= g) (an : 0 <= a) (a1 : a <= s^+2) (jn : 0 <= j)
  (je : j <= e) (j1 : j <= n%:R) (rad : r <= j*u^+2)
  (dot : p <= 2*s^+2) (zn : 0 <= z) (wn : 0 <= w) (dn : 0 <= d)
  (cn : 0 <= c) (major : g*(1+u^+2) <= b) (global : `|h-2*j| <= 10*j).

(** Source for [aer_excess_body_radial]: blueprint eq:ex:rough-height.
    The displacement part of the Gaussian weight absorbs
    the radial direction in the defect. *)
Lemma aer_excess_body_radial : M <= a*(b*j)+g* p.
Proof.
have le : r-j <= j*u^+2 by move: rad jn; lra.
have step := ler_wpM2r jn (le_trans
  (ler_wpM2l gn (ltac:(by rewrite lerDr) : u^+2 <= 1+u^+2)) major).
rewrite lerD2r; apply: (le_trans (ler_wpM2l (mulr_ge0 gn an) le)).
apply: (le_trans _ (ler_wpM2l an step)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_excess_body_value]: blueprint eq:ex:moment-derivative.
    The loss on the moment itself has coefficient d. The
    complement costs a multiple of the larger Gaussian mass. *)
Theorem aer_excess_body_value :
    (a <= d*s^+2 /\ p <= 2*d*a) \/ b <= w ->
    M <= 2*d*(g*a)+d*s^+2*(b*e)+(n%:R+2)*cost.
Proof.
move=> cases.
have gb : g <= b := le_trans
  (ler_peMr gn (ltac:(by rewrite lerDl sqr_ge0) : 1 <= 1+u^+2)) major.
have bn := le_trans gn gb.
have ds := mulr_ge0 dn (sqr_ge0 s).
have en := le_trans jn je.
have paid := mulr_ge0 (sqr_ge0 s) wn.
apply: (le_trans aer_excess_body_radial).
case: cases=> [[small low]|far].
- have main := ler_pM an (mulr_ge0 bn jn) small (ler_wpM2l bn je).
  have time := ler_wpM2l gn low.
  apply: (le_trans (lerD main time)).
  have id : d*s^+2*(b*e)+g*(2*d*a) = 2*d*(g*a)+d*s^+2*(b*e) by ring.
  by rewrite id lerDl (mulr_ge0 (addr_ge0 (ler0n R n) (ler0n R 2)) paid).
have main := ler_pM an (mulr_ge0 bn jn) a1 (ler_pM bn jn far j1).
have time := le_trans (ler_wpM2l gn dot)
  (ler_wpM2r (mulr_ge0 (ler0n R 2) (sqr_ge0 s)) (le_trans gb far)).
apply: (le_trans (lerD main time)).
have id : s^+2*(w*n%:R)+w*(2*s^+2) = (n%:R+2)*cost by ring.
rewrite id lerDr.
exact (addr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 2) dn) (mulr_ge0 gn an))
  (mulr_ge0 ds (mulr_ge0 bn en))).
Qed.

(** Source for [aer_excess_body_trace]: blueprint eq:ex:transition.
    The transition tilt z equals the tilt where the multiplier
    is outside its region of quadratic approximation. *)
Theorem aer_excess_body_trace :
    `|h-2*j| <= 2*c*j \/ z = j \/ b <= w ->
    `|H| <= 2*c*J+10*s^+2*(g*z)+10*n%:R*cost.
Proof.
have gj := mulr_ge0 gn jn.
have gw := mulr_ge0 gn zn.
have gap := mulr_ge0 (sqr_ge0 s) wn.
have jn0 := mulr_ge0 (sqr_ge0 s) gj.
have first := mulr_ge0 (mulr_ge0 (ler0n R 2) cn) jn0.
have second := mulr_ge0 (mulr_ge0 (ler0n R 10) (sqr_ge0 s)) gw.
have last := mulr_ge0 (mulr_ge0 (ler0n R 10) (ler0n R n)) gap.
have id : H = s^+2*g*(h-2*j) by ring.
rewrite id normrM (ger0_norm (mulr_ge0 (sqr_ge0 s) gn)).
case=> [near|other].
- apply: (le_trans (ler_wpM2l (mulr_ge0 (sqr_ge0 s) gn) near)).
  have same : s^+2*g*(2*c*j) = 2*c*J by ring.
  by rewrite same -addrA lerDl addr_ge0.
apply: (le_trans (ler_wpM2l (mulr_ge0 (sqr_ge0 s) gn) global)).
case: other=> [eqn|far].
- have same : s^+2*g*(10*j) = 10*s^+2*(g*z) by rewrite eqn; ring.
  rewrite same; lra.
have gb : g <= b := le_trans
  (ler_peMr gn (ltac:(by rewrite lerDl sqr_ge0) : 1 <= 1+u^+2)) major.
have le := ler_wpM2l (mulr_ge0 (ler0n R 10) (sqr_ge0 s))
  (ler_pM gn jn (le_trans gb far) j1).
apply: (le_trans _ (le_trans le _)).
- by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
have same : 10*s^+2*(w*n%:R) = 10*n%:R*cost by ring.
by rewrite same lerDr addr_ge0.
Qed.
End ExcessBody.
