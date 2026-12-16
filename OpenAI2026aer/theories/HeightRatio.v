(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The error coefficients in the logarithmic height derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section HeightRatio.
Variable R : realType.

(** Source for [aer_height_moment_cost]: blueprint in:frequency,
    after eq:in:heightidentity. Estimate the cost of replacing
    the uncorrected second moment by H. *)
Lemma aer_height_moment_cost (m L r d p E R0 G H : R) :
  0 <= m -> 0 <= L -> 0 <= r -> 0 <= p -> 0 <= E -> 0 <= R0 ->
  G <= H+d^+2*(2 * p*E+4*R0) ->
  (m+L*r)*G <= (m+L*r)*H+(m+L*r)*d^+2*(2 * p+4)*(E+R0).
Proof.
move=> m0 l0 r0 p0 e0 u0 high.
have sign := addr_ge0 m0 (mulr_ge0 l0 r0).
apply: (le_trans (ler_wpM2l sign high)).
rewrite mulrDr lerD2l mulrA -[leRHS]mulrA.
apply: (ler_wpM2l (mulr_ge0 sign (sqr_ge0 d))).
have := mulr_ge0 p0 u0; nra.
Qed.

(** Source for [aer_height_ratio]: blueprint in:frequency,
    eq:in:heightfrequency. The flux estimate is the one obtained
    from the normal test. *)
Theorem aer_height_ratio (m L r d p E R0 G H F J dH W eps C eta : R) :
  0 <= m -> 0 <= L -> 0 <= r -> 0 <= p -> 0 <= E -> 0 <= R0 -> 0 < H ->
  0 <= eps -> L+2*W*r <= C -> 2*eps+(m+L*r)*d^+2*(2 * p+4) <= eta ->
  G <= H+d^+2*(2 * p*E+4*R0) -> `|E-F| <= W*r^+2*H+eps*E ->
  0 <= J <= (m+L*r)*G+2*F -> dH = J-m*H ->
  -m <= dH/H <= 2*(E/H)+C*r+eta*(E/H+R0/H).
Proof.
move=> m0 l0 r0 p0 e0 u0 h0 ep lc ee high flux /andP[j0 bound] ->.
rewrite ler_pdivlMr // ler_pdivrMr //.
apply/andP; split; first by lra.
have first := aer_height_moment_cost m0 l0 r0 p0 e0 u0 high.
have second : F-E <= W*r^+2*H+eps*E.
  by apply: (le_trans _ flux); rewrite -[E-F]opprB normrN ler_norm.
have hr := ler_wpM2r (mulr_ge0 r0 (ltW h0)) lc.
have err := ler_wpM2r (addr_ge0 e0 u0) ee.
have extra := mulr_ge0 ep u0.
have hn := lt0r_neq0 h0.
have same : (2*(E/H)+C*r+eta*(E/H+R0/H))*H =
    2*E+C*r*H+eta*(E+R0) by field; exact hn.
rewrite same; clear hn flux high; nra.
Qed.
End HeightRatio.
