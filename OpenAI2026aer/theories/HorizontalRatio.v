(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The second frequency inequality, before and after division
    by the height. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HorizontalRatio.
Variable R : realType.

(** Source for [aer_horizontal_collar_cost]: blueprint in:frequency,
    after eq:in:horizontalidentity. The factor of the collar
    estimate is the square of the radius. *)
Lemma aer_horizontal_collar_cost (B C E H R0 r t : R) :
  0 <= H -> 0 <= R0 -> 0 <= C -> 0 <= t -> r^+2 <= 1 ->
  `|B| <= r^+2 * (C*(E+r^+2*H) + t*R0) ->
  `|B| <= C*r^+2*(H+E)+t*R0.
Proof.
move=> h0 u0 c0 t0 r1 le.
have small : r^+2*H <= H by rewrite -[leRHS]mul1r ler_wpM2r.
have last : r^+2*(t*R0) <= t*R0 by rewrite -[leRHS]mul1r ler_wpM2r ?mulr_ge0.
apply: (le_trans le); rewrite mulrDr.
apply: lerD=> //; rewrite mulrA [r^+2*C]mulrC [H+E]addrC.
exact: (ler_wpM2l (mulr_ge0 c0 (sqr_ge0 r)) (lerD (lexx E) small)).
Qed.

(** Source for [aer_horizontal_absorb]: blueprint in:frequency,
    eq:in:horizontalfrequency. H is the height, R0 the radial
    energy, L the weighted reference integral and M the tilt
    coefficient of the horizontal error. *)
Lemma aer_horizontal_absorb (B H E R0 L c M U K t r C eta : R) :
  0 <= H -> 0 <= E -> 0 <= R0 -> 0 <= r -> 0 <= t ->
  0 <= M -> K <= C -> c+U <= C -> t+M <= eta ->
  `|B| <= c*r^+2*(H+E)+t*R0 ->
  L <= U*r^+2*(H+E)+M*E ->
  `|B|+L+K*r*Num.sqrt (R0*H) <= C*(r*Num.sqrt (R0*H)+r^+2*(H+E))+eta*(E+R0).
Proof.
move=> h0 e0 u0 r0 t0 m0 kc uc te be le.
have kc' := ler_wpM2r (mulr_ge0 r0 (sqrtr_ge0 (R0*H))) kc.
have uc' := ler_wpM2r (mulr_ge0 (sqr_ge0 r) (addr_ge0 h0 e0)) uc.
have te' := ler_wpM2r (addr_ge0 e0 u0) te.
have extra := addr_ge0 (mulr_ge0 t0 e0) (mulr_ge0 m0 u0).
apply: (le_trans (lerD (lerD be le) (lexx _))).
apply: (le_trans _ (le_trans (lerD (lerD kc' uc') te') _)).
- rewrite -subr_ge0.
  have iden : (K*(r*Num.sqrt (R0*H)) + (c+U)*(r^+2*(H+E)) +
      (t+M)*(E+R0)) - (c*r^+2*(H+E)+t*R0 +
      (U*r^+2*(H+E)+M*E)+K*r*Num.sqrt (R0*H)) = t*E+M*R0 by ring.
  by rewrite iden.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
(** Source for [aer_horizontal_lift_cost]: blueprint in:frequency,
    after eq:in:horizontalidentity. Keep the term proportional
    to d r E in the coefficient of the error. *)
Lemma aer_horizontal_lift_cost (H E L l C Q M r d : R) :
  0 <= H -> 0 <= E -> 0 <= l -> 0 <= C -> 0 <= Q -> d^+2 <= 1 ->
  L <= C*r^+2*(H+d^+2*E) ->
  l*L + (M+(l+Q)*r^+2)*E <=
    (l*C+(l+Q))*r^+2*(H+E)+M*E.
Proof.
move=> h0 e0 l0 c0 q0 d1 le.
have small : d^+2*E <= E by rewrite -[leRHS]mul1r ler_wpM2r.
have ll := ler_wpM2l l0 (le_trans le (ler_wpM2l
  (mulr_ge0 c0 (sqr_ge0 r)) (lerD (lexx H) small))).
have sign := mulr_ge0 (mulr_ge0 (addr_ge0 l0 q0) (sqr_ge0 r)) h0.
apply: (le_trans (lerD ll (lexx _))).
rewrite -subr_ge0.
have iden : (l*C+(l+Q))*r^+2*(H+E)+M*E -
    (l*(C*r^+2*(H+E))+(M+(l+Q)*r^+2)*E) = (l+Q)*r^+2*H by ring.
by rewrite iden.
Qed.

(** Source for [aer_horizontal_ratio]: blueprint in:frequency,
    eq:in:horizontalfrequency. *)
Theorem aer_horizontal_ratio (A dA H E R0 C r eta : R) :
  0 < H -> 0 <= R0 ->
  `|dA-(2*A-E+R0)| <= C*(r*Num.sqrt (R0*H)+r^+2*(H+E))+eta*(E+R0) ->
  `|dA/H-(2*(A/H)-E/H+R0/H)| <=
    C*(r*Num.sqrt (R0/H)+r^+2*(1+E/H))+eta*(E/H+R0/H).
Proof.
move=> h0 r0 high.
have hn := lt0r_neq0 h0.
have iden : dA/H-(2*(A/H)-E/H+R0/H) = (dA-(2*A-E+R0))/H by ring.
have root : Num.sqrt (R0*H) = Num.sqrt (R0/H)*H.
  have same : R0*H = R0/H * H^+2 by rewrite expr2 mulrA divfK.
  by rewrite same (@sqrtrM R _ _ (divr_ge0 r0 (ltW h0))) sqrtr_sqr (ger0_norm (ltW h0)).
rewrite iden normrM normfV (ger0_norm (ltW h0)) ler_pdivrMr //.
apply: (le_trans high).
rewrite root le_eqVlt; apply/orP; left; apply/eqP; field; exact hn.
Qed.
(** Source for [aer_horizontal_frequency_bound]: blueprint in:frequency,
    eq:in:horizontalfrequency. Here t includes the norm of the
    multiplier in the collar estimate. S is the coefficient of
    E plus R0 from the stress replacement. *)
Theorem aer_horizontal_frequency_bound (A dA B E R0 H L r d l Q W K M S c t C eta : R) :
  0 < H -> 0 <= E -> 0 <= R0 -> 0 <= r -> r^+2 <= 1 -> d^+2 <= 1 ->
  0 <= l -> 0 <= Q -> 0 <= W -> 0 <= M -> 0 <= c -> 0 <= t ->
  K <= C -> c+(l*W+(l+Q)) <= C -> t+M+S <= eta ->
  `|B| <= r^+2*(c*(E+r^+2*H)+t*R0) -> L <= W*r^+2*(H+d^+2*E) ->
  `|dA-(2*A-E+R0)| <= `|B|+(l*L+(M+(l+Q)*r^+2)*E)+
    (K*r*Num.sqrt (R0*H)+S*(E+R0)) ->
  `|dA/H-(2*(A/H)-E/H+R0/H)| <=
    C*(r*Num.sqrt (R0/H)+r^+2*(1+E/H))+eta*(E/H+R0/H).
Proof.
move=> h0 e0 u0 r0 r1 d1 l0 q0 w0 m0 c0 t0 kc cc te collar wt le.
apply: (aer_horizontal_ratio h0 u0).
have he := aer_horizontal_collar_cost (ltW h0) u0 c0 t0 r1 collar.
have hl := aer_horizontal_lift_cost M (ltW h0) e0 l0 w0 q0 d1 wt.
apply: (le_trans le).
rewrite addrA.
have sum := aer_horizontal_absorb (ltW h0) e0 u0 r0 t0 m0 kc cc (lexx _) he hl.
apply: (le_trans (lerD sum (lexx _))).
rewrite -addrA lerD2l -mulrDl.
exact (ler_wpM2r (addr_ge0 e0 u0) te).
Qed.
End HorizontalRatio.
