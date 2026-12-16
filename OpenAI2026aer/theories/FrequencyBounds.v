(** OpenAI (2026), Lemmas 8.1 and 8.2 and Proposition 8.3,
    blueprint in:bootstrap. We denote the square root of the radial
    quotient by w. The derivatives v and h are the outward logarithmic
    derivatives of A and H divided by H. The inward derivative of P is
    P h - v. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FrequencyBounds.
Variable R : realType.

(** Source for [aer_frequency_estimates]: blueprint in:collar,
    eq:in:collarestimates with multiplier one, and in:frequency,
    eq:in:normalfrequency to eq:in:heightfrequency, after division
    by H. The error eta also bounds the unit error of Lemma 8.1. *)
Record aer_frequency_estimates (m C r g eta P N w v h : R) : Prop := {
  aer_energy_nonnegative : 0 <= N;
  aer_radial_nonnegative : 0 <= w;
  aer_collar_absolute : `|P| <= C*(N+r^+2)+eta*w^+2;
  aer_collar_signed : 2*P <= N+C*g*(N+1)+C*r^+2+eta*w^+2;
  aer_normal_frequency : N <= w+C*r^+2+eta*N;
  aer_horizontal_frequency :
    `|v-(2*P-N+w^+2)| <= C*(r*w+r^+2*(1+N))+eta*(N+w^+2);
  aer_height_frequency_lower : -m <= h;
  aer_height_frequency_upper : h <= 2*N+C*r+eta*(N+w^+2)
}.

(** Source for [aer_reduced_frequency_estimates]: blueprint
    in:bootstrap. The common bound u for Cr and Cr squared is chosen
    after fixing the constants of Lemmas 8.1 and 8.2. *)
Record aer_reduced_frequency_estimates (m C u G e P N w v h : R) : Prop := {
  aer_dimension_bound : 0 <= m;
  aer_collar_constant : 1 <= C;
  aer_radius_error : 0 <= u <= 1/100;
  aer_signed_error : 0 <= G;
  aer_unit_error : 0 <= e <= u;
  aer_energy_positive : 0 <= N;
  aer_radial_positive : 0 <= w;
  aer_absolute_bound : `|P| <= C*(N+1)+e*w^+2;
  aer_signed_bound : 2*P <= N+G*(N+1)+u+e*w^+2;
  aer_normal_bound : N <= w+u+e*N;
  aer_horizontal_bound : 2*P-N+w^+2-u*(w+1+N)-e*(N+w^+2) <= v;
  aer_height_lower : -m <= h;
  aer_height_upper : h <= 2*N+u+e*(N+w^+2)
}.

(** Source for [aer_reduce_frequency_errors]: blueprint in:bootstrap.
    Only the lower bound for v enters the inward comparison. *)
Lemma aer_reduce_frequency_errors (m C r g e P N w v h u : R) :
  0 <= m -> 1 <= C -> 0 <= r <= 1 -> 0 <= g ->
  0 <= e <= u -> C*r <= u -> u <= 1/100 ->
  aer_frequency_estimates m C r g e P N w v h ->
  aer_reduced_frequency_estimates m C u (C*g) e P N w v h.
Proof.
move=> m0 C1 /andP[r0 r1] g0 eu Cr small [N0 w0 ab signed normal horizontal lo hi].
have C0 : 0 <= C by lra.
have u0 := le_trans (andP eu).1 (andP eu).2.
have r2 : r^+2 <= r by rewrite expr2; nra.
have Cr2 := le_trans (ler_wpM2l C0 r2) Cr.
constructor=> //.
- by rewrite u0 small.
- exact: mulr_ge0 C0 g0.
- apply: le_trans ab _; apply: lerD=> //.
  by apply: (ler_wpM2l C0); rewrite lerD2l; exact: le_trans r2 r1.
- by lra.
- by lra.
- have lower := le_trans (ler_norm (- (v-(2*P-N+w^+2))))
    (ltac:(by rewrite normrN; exact: horizontal)).
  have one : 0 <= 1+N by lra.
  have off := ler_wpM2r w0 Cr.
  have main := ler_wpM2r one Cr2.
  by rewrite mulrDr !mulrA in lower; rewrite !mulrDr; lra.
by lra.
Qed.

Variables m C u G e P N w v h : R.
Local Notation bounds := (aer_reduced_frequency_estimates m C u G e P N w v h).

(** Source for [aer_energy_from_radial]: blueprint in:bootstrap.
    Absorb the last term of eq:in:normalfrequency. *)
Lemma aer_energy_from_radial :
  bounds -> N <= 2*w+1.
Proof.
move=> [_ _ /andP[_ small] _ /andP[_ eu] N0 w0 _ _ normal _ _ _].
have step := ler_wpM2r N0 (le_trans eu small).
lra.
Qed.

(** Source for [aer_large_frequency_radial]: blueprint in:bootstrap,
    first inequality of eq:in:largefrequency. One may take any
    positive t below both the absolute frequency and 1/(2e). *)
Lemma aer_large_frequency_radial (t : R) :
  bounds -> 8*C <= `|P| -> 0 <= t -> t <= `|P| -> e*t <= 1/2 ->
  t * `|P| <= 64 * C^+2 * w^+2.
Proof.
move=> data high t0 tp et.
have Nw := aer_energy_from_radial data.
have [_ C1 /andP[_ small] _ /andP[e0 eu] N0 w0 absolute _ _ _ _ _] := data.
have C0 : 0 <= C by lra.
have w1 : 1 <= w.
  rewrite leNgt; apply/negP=> low.
  have n4 : N+1 <= 4 by lra.
  have charge := ler_wpM2l C0 n4.
  have ww : w^+2 <= 1 by rewrite expr2; nra.
  have error := ler_wpM2l e0 ww.
  lra.
have n : N+1 <= 4*w by lra.
have main := ler_wpM2l C0 n.
case: (leP `|P| (8*C*w))=> low.
- have wp : 0 <= 8*C*w by apply: le_trans (normr_ge0 P) low.
  have square := ler_wpM2r (normr_ge0 P) (le_trans tp low).
  have square' := ler_wpM2l wp low.
  by rewrite !expr2; nra.
have paid : `|P| <= 2*e*w^+2 by nra.
have bound := ler_wpM2l t0 paid.
have less := ler_wpM2r (sqr_ge0 w) et.
have last : 1 <= 64*C^+2 by rewrite expr2; nra.
have := ler_wpM2r (sqr_ge0 w) last.
by nra.
Qed.

(** Source for [aer_large_frequency_mass]: blueprint in:bootstrap,
    second inequality of eq:in:largefrequency. *)
Lemma aer_large_frequency_mass :
  bounds -> 1 <= `|P| -> 64 * `|P| <= w^+2 -> w^+2/2 <= v.
Proof.
move=> data one high.
have Nw := aer_energy_from_radial data.
have [_ _ /andP[_ small] _ /andP[_ eu] N0 w0 _ _ _ horizontal _ _] := data.
have w8 : 8 <= w by rewrite expr2 in high; nra.
have money : 8*w <= w^+2 by rewrite expr2; nra.
have add : 0 <= w+1+N by lra.
have first := ler_wpM2r add small.
have sum : 0 <= N+w^+2 by rewrite addr_ge0 // sqr_ge0.
have second := ler_wpM2r sum (le_trans eu small).
have neg : -P <= `|P| by rewrite -[leRHS]normrN; exact: ler_norm.
lra.
Qed.
(** Source for [aer_quotient_derivative_bound]: blueprint in:bootstrap,
    the first estimate in the proof of eq:in:moderatefrequency. *)
Lemma aer_quotient_derivative_bound :
  bounds -> 0 <= P ->
  P*h-v <= 2*P*N-2*P+N-w^+2+u*(w+1+N+P)+e*(1+P)*(N+w^+2).
Proof.
move=> [_ _ _ _ _ _ _ _ _ _ horizontal _ height] P0.
have scaled := ler_wpM2l P0 height.
rewrite -(_ : P*(2*N+u+e*(N+w^+2)) -
    (2*P-N+w^+2-u*(w+1+N)-e*(N+w^+2)) =
    2*P*N-2*P+N-w^+2+u*(w+1+N+P)+e*(1+P)*(N+w^+2)); last by ring.
by lra.
Qed.

(** Source for [aer_large_radial_derivative]: blueprint in:bootstrap.
    If the radial term is large compared with P squared, its sign
    controls the derivative. *)
Lemma aer_large_radial_derivative :
  bounds -> 1 <= P -> 8*P <= w -> e*(1+P) <= u -> P*h-v <= 0.
Proof.
move=> data P1 large small.
have P0 := le_trans ler01 P1.
apply: le_trans (aer_quotient_derivative_bound data P0) _.
have [_ _ /andP[_ u1] _ /andP[_ eu] N0 w0 _ _ normal _ _ _] := data.
have N2 : N <= 2*w by have := ler_wpM2r N0 (le_trans eu u1); lra.
have w8 : 8*w <= w^+2 by rewrite expr2; nra.
have mixed : 2*P*N <= w^+2/2.
  have := ler_wpM2l P0 N2; have := ler_wpM2l w0 large.
  by rewrite expr2; lra.
have r0 : 0 <= w+1+N+P by lra.
have e0 : 0 <= N+w^+2 by rewrite addr_ge0 // sqr_ge0.
have first := ler_wpM2r r0 u1.
have second := ler_wpM2r e0 (le_trans small u1).
lra.
Qed.

(** Source for [aer_moderate_radial_terms]: blueprint in:bootstrap.
    Below the radial threshold the signed estimate bounds the deficit
    of N from 2P. The normal estimate bounds the deficit of w from N. *)
Lemma aer_moderate_radial_terms :
  bounds -> 1 <= P -> w <= 8*P -> G*P <= u -> e*(1+P)*P <= u ->
  [ /\ N <= 10*P, 2*P-76*u <= N & N-w <= 11*u ].
Proof.
move=> [_ _ /andP[u0 u1] G0 /andP[e0 eu] N0 w0 _ signed normal _ _ _]
  P1 w8 GP eP.
have N10 : N <= 10*P by have := ler_wpM2r N0 (le_trans eu u1); lra.
have P0 := le_trans ler01 P1.
have ePP : e*P*P <= u by have := mulr_ge0 e0 P0; nra.
have eP' : e*P <= u by have := ler_wpM2l (mulr_ge0 e0 P0) P1; lra.
have G1 : G*(N+1) <= 11*u by have := ler_wpM2l G0 N10; have := ler_wpM2l G0 P1; lra.
have ew : e*w^+2 <= 64*u.
  have square : w^+2 <= 64*(P*P).
    have := lerXn2r 2 w0 (le_trans w0 w8) w8; rewrite !expr2; lra.
  have := ler_wpM2l e0 square; lra.
have last := ler_wpM2l e0 N10.
split=> //; lra.
Qed.
(** Source for [aer_moderate_frequency_derivative]: blueprint in:bootstrap,
    eq:in:moderatefrequency. The coefficient of N in the signed collar
    estimate gives the factor (N-1)(N-2P). *)
Theorem aer_moderate_frequency_derivative :
  bounds -> 1 <= P -> G*P <= u -> e*(1+P)*P <= u ->
  P*h-v <= 1536*u*P.
Proof.
move=> data P1 GP eP.
have P0 := le_trans ler01 P1.
have u0 := (andP (aer_radius_error data)).1.
have e0 := (andP (aer_unit_error data)).1.
have e1 : 0 <= e*(1+P) by rewrite mulr_ge0 //; lra.
have small : e*(1+P) <= u by have := ler_wpM2l e1 P1; lra.
case: (leP (8*P) w)=> large.
- apply: le_trans (aer_large_radial_derivative data P1 large small) _.
  by rewrite !mulr_ge0 ?ler0n.
have w8 := ltW large.
have main := aer_quotient_derivative_bound data P0.
have [N10 low near] := aer_moderate_radial_terms data P1 w8 GP eP.
have N0 := aer_energy_positive data.
have w0 := aer_radial_positive data.
have u1 := (andP (aer_radius_error data)).2.
have one : 0 <= N-1 by lra.
have principal : 2*P*N-2*P+N-N^+2 <= 760*u*P.
  have product := ler_wpM2l one low.
  have scale := ler_wpM2l u0 N10.
  by rewrite expr2; lra.
have gap : N^+2-w^+2 <= 198*u*P.
  have nonneg : 0 <= N+w by lra.
  have product := ler_wpM2r nonneg near.
  have scale := ler_wpM2l u0 (lerD N10 w8).
  by rewrite !expr2; lra.
have loss : u*(w+1+N+P) <= 20*u*P.
  have size : w+1+N+P <= 20*P by lra.
  by have := ler_wpM2l u0 size; lra.
have paid : e*(1+P)*(N+w^+2) <= 74*u*P.
  have square := lerXn2r 2 w0 (le_trans w0 w8) w8.
  have normal := ler_wpM2l u0 N10.
  have first := ler_wpM2r N0 small.
  have second := ler_wpM2r P0 eP.
  have charge := ler_wpM2l e1 square.
  by rewrite !expr2 in charge *; lra.
have nonneg := mulr_ge0 u0 P0.
clear -main principal gap loss paid nonneg.
lra.
Qed.
(** Source for [aer_bounded_height_derivative]: blueprint in:bootstrap,
    the integration of eq:in:heightfrequency after P is bounded. *)
Lemma aer_bounded_height_derivative : bounds -> h <= 12+w^+2.
Proof.
move=> data; have energy := aer_energy_from_radial data.
have [_ _ /andP[_ small] _ /andP[_ eu] N0 w0 _ _ _ _ _ upper] := data.
have positive : 0 <= N+w^+2 by rewrite addr_ge0 // sqr_ge0.
have step := ler_wpM2r positive (le_trans eu small).
have local := sqr_ge0 (w-3).
by rewrite !expr2 in local step upper *; lra.
Qed.

(** Source for [aer_energy_constant]: blueprint in:bootstrap.
    One choice for the additive constant in eq:in:integralenergy. *)
Definition aer_energy_constant (k B : R) := (4*B+6)^+2+B*(k+5)+4.

(** Source for [aer_integral_energy_derivative]: blueprint in:bootstrap,
    eq:in:integralenergy. At negative P the lower bound for h gives
    the upper bound for P h. *)
Theorem aer_integral_energy_derivative (B : R) :
  bounds -> `|P| <= B -> e*(1+B) <= 1/8 ->
  P*h-v <= aer_energy_constant m B - w^+2/2.
Proof.
move=> data absP error.
have energy := aer_energy_from_radial data.
have [m0 _ /andP[u0 small] _ /andP[e0 _] N0 w0 _ _ _ horizontal lo hi] := data.
have B0 := le_trans (normr_ge0 P) absP.
move: absP=> /[dup] absP; rewrite ler_norml=> /andP[Pl Pu].
have nn : 0 <= N+w^+2 by rewrite addr_ge0 // sqr_ge0.
have plus := mulr_ge0 e0 nn.
have product : P*h <= B*(m+2*N+u+e*(N+w^+2)).
  apply: le_trans (ler_norm _) _; rewrite normrM.
  apply: (ler_pM (normr_ge0 P) (normr_ge0 h) absP).
  by rewrite ler_norml; apply/andP; split; lra.
have first : B*(m+2*N+u) <= B*(m+4*w+3).
  apply: (ler_wpM2l B0); lra.
have second := ler_wpM2r nn error.
have sum : 0 <= w+1+N by lra.
have third := ler_wpM2r sum small.
have main : P*h-v <= B*(m+4*w+3)+2*B+N-w^+2+(w+1+N)/100+(N+w^+2)/8.
  clear -product first second third Pl horizontal; lra.
have square := sqr_ge0 (4*B+6-w/2).
clear -main square energy w0.
have w2 := sqr_ge0 w.
rewrite /aer_energy_constant; rewrite !expr2 in main square w2 *; lra.
Qed.
End FrequencyBounds.
