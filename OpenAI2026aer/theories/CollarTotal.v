(** OpenAI (2026), Lemma 8.1.
    Addition of the two parts of the radial cutoff. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

From OpenAI2026aer Require Import CollarAbsorption.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [aer_collar_constant]: blueprint in:collar,
    eq:in:collarestimates. Take the larger of the two constants
    for the absolute and the signed bound. *)
Definition aer_collar_constant (R : realType) (C : R) :=
  Num.max (C*(1+C)+(1+C)) (C*(C+(1+C))+2*(1+C)).

Section CollarTotal.
Variables (R : realType) (E H G r d g C : R).
Local Notation Y := (E+r^+2*H).
Local Notation X := (g*(E+H)+r^+2*H).
Hypotheses (ep : 0 <= E) (hp : 0 <= H) (cp : 0 <= C)
  (r1 : r^+2 <= 1) (g0 : 0 <= g) (g1 : g <= 1) (dg : d^+2 <= g)
  (weight : G <= C*r^+2*(H+d^+2*E)).
Variables (e R0 : R).
Hypotheses (e0 : 0 <= e) (eg : e <= g) (rp : 0 <= R0).
Local Notation K := (aer_collar_constant C).
Local Notation thin := (e*(E+R0)+C*(r^+2*H)).

(** Source for [aer_collar_thin_error]: blueprint in:collar,
    after eq:in:thinmass. Only the coefficient of the radial
    energy is doubled when adding the two signed estimates. *)
Lemma aer_collar_thin_error (W : R) :
  g*E <= W -> r^+2*H <= W ->
  thin <= (1+C)*W+e*R0.
Proof.
move=> tilt ht.
rewrite mulrDr addrAC mulrDl mul1r.
exact (lerD (lerD (le_trans (ler_wpM2r ep eg) tilt) (ler_wpM2l cp ht)) (lexx _)).
Qed.

(** Source for [aer_collar_total_absolute]: blueprint in:collar,
    eq:in:bulkvariation and eq:in:thinmass. The same multiplier
    norm multiplies the radial error on the right. *)
Lemma aer_collar_total_absolute (a b M : R) :
  0 <= M -> `|a| <= M*(C*(E+G)) -> `|b| <= M*thin ->
  `|a+b| <= M*(K*Y+(2*e)*R0).
Proof.
move=> m0 bulk edge.
have h0 := mulr_ge0 (sqr_ge0 r) hp.
have ey : E <= Y := ler_wpDr h0 (lexx _).
have hy : r^+2*H <= Y := ler_wpDl ep (lexx _).
have [ref _] := aer_collar_reference ep hp cp r1 g0 g1 dg weight.
have base : E+G <= (1+C)*Y by rewrite mulrDl mul1r; exact (lerD ey ref).
have part := aer_collar_thin_error (le_trans (ler_piMl ep g1) ey) hy.
apply: (le_trans (ler_normD _ _) (le_trans (lerD bulk edge) _)).
rewrite -mulrDr.
apply: (ler_wpM2l m0).
apply: (le_trans (lerD (ler_wpM2l cp base) part)).
rewrite addrA mulrA -mulrDl.
apply: lerD.
- by apply: (ler_wpM2r (addr_ge0 ep h0)); rewrite le_max lexx.
by apply: (ler_wpM2r rp); rewrite ler_peMl // ler1n.
Qed.

(** Source for [aer_collar_total_signed]: blueprint in:collar,
    eq:in:collarestimates, second line. Retain the coefficient
    one before E and charge the other tilt terms to gE. *)
Theorem aer_collar_total_signed (a b : R) :
  2*a <= E+C*G+g*(C*(E+G)+C*H) -> `|b| <= thin ->
  2*(a+b) <= E+K*g*(E+H)+K*r^+2*H+(2*e)*R0.
Proof.
move=> bulk edge.
have h0 := mulr_ge0 (sqr_ge0 r) hp.
have ge0 := mulr_ge0 g0 (addr_ge0 ep hp).
have gx := ler_wpDr h0 (lexx (g*(E+H))).
have ex := le_trans (ler_wpM2l g0 (ler_wpDr hp (lexx E))) gx.
have part := aer_collar_thin_error ex (ler_wpDl ge0 (lexx _)).
have main := aer_collar_bulk_remainder ep hp cp r1 g0 g1 dg weight.
rewrite -addrA in bulk.
have total := lerD (le_trans bulk (lerD (lexx _) main))
  (ler_wpM2l (ler0n R 2) (le_trans (ler_norm b) (le_trans edge part))).
rewrite mulrDr.
apply: (le_trans total).
have norm : forall J : R, E+J*g*(E+H)+J*r^+2*H+(2*e)*R0 =
    E+J*X+(2*e)*R0 by move=> J; ring.
rewrite norm (mulrDr 2) addrA mulrA.
rewrite -(addrA E) -mulrDl (mulrA 2 e).
by apply: lerD=> //; rewrite lerD2l; apply: (ler_wpM2r (addr_ge0 ge0 h0));
  rewrite le_max lexx orbT.
Qed.
End CollarTotal.
