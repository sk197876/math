(** OpenAI (2026), Lemma 8.1.
    The two errors on the thin part. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ThinError.
Variable R : realType.

(** Source for [aer_thin_coefficient]: blueprint in:collar,
    after eq:in:thinmass. Include the coefficient of the
    error in the divergence of the radial field. *)
Definition aer_thin_coefficient (k D : R) :=
  32 + 2*(2*k)^+2 + 1 + D + 1.

(** Source for [aer_thin_error]: blueprint in:collar,
    eq:in:thinmass. The variable h is sigma squared.
    The two errors have the same bound on the multiplier. *)
Theorem aer_thin_error (k D r d h M E P Z A B : R) :
  0 <= D -> 0 <= M -> 0 <= d*r <= h -> h <= 1 ->
  0 <= E -> 0 <= P -> 0 <= Z ->
  `|A| <= M*(32*h*P+2*(2*(k*(d*r)))^+2*E)+M*h*E+D*(M*h)*(E+Z) ->
  `|B| <= M*h*(E+Z) ->
  `|A-B| <= M*(aer_thin_coefficient k D*h*(E+P+Z)).
Proof.
move=> dp mp /andP[d0 dh] h1 ep pp zp upper cut.
have hp := le_trans d0 dh.
have sq := le_trans (lerXn2r 2 d0 hp dh) (ltac:(by rewrite expr2; exact (ler_piMl hp h1)) :
  h^+2 <= h).
pose Y := E+P+Z.
have part : E+Z <= Y by rewrite /Y lerD2r lerDl.
have L : E <= Y := le_trans (ler_wpDr zp (lexx _)) part.
have R0 : P <= Y := le_trans (ler_wpDl ep (lexx _)) (ler_wpDr zp (lexx _)).
have q0 := mulr_ge0 mp hp.
have term : 2*(2*(k*(d*r)))^+2*E <= 2*(2*k)^+2*h*Y.
  rewrite (mulrA 2 k) exprMn mulrA.
  exact (ler_pM (mulr_ge0 (mulr_ge0 (ler0n R 2) (sqr_ge0 _)) (sqr_ge0 _)) ep
    (ler_wpM2l (mulr_ge0 (ler0n R 2) (sqr_ge0 _)) sq) L).
have rad := ler_wpM2l (mulr_ge0 (ler0n R 32) hp) R0.
have total := lerD (lerD (ler_wpM2l mp (lerD rad term)) (ler_wpM2l q0 L))
  (ler_wpM2l (mulr_ge0 dp q0) part).
apply: (le_trans (ler_normB _ _)).
apply: (le_trans (lerD (le_trans upper total) (le_trans cut (ler_wpM2l q0 part)))).
by rewrite /aer_thin_coefficient /Y le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_thin_to_collar]: blueprint in:collar,
    after eq:in:thinmass. Absorb the reference energy Z
    using the first weight estimate. *)
Lemma aer_thin_to_collar (C B L h M E P H r Z : R) :
  1 <= C -> 0 <= L -> L*(1+C) <= B -> 0 <= h -> B*h <= 1 ->
  0 <= M -> 0 <= E -> 0 <= P -> 0 <= H ->
  Z <= C*(E+r^+2*H) ->
  M*(L*h*(E+P+Z)) <= M*((B*h)*(E+P)+C*(r^+2*H)).
Proof.
move=> c1 lp lb hp bh mp ep pp h0 upper.
have cp := le_trans ler01 c1.
have u := addr_ge0 ep pp.
have v0 := addr_ge0 u (mulr_ge0 (sqr_ge0 r) h0).
apply: (ler_wpM2l mp).
have le : E+P+Z <= (1+C)*(E+P+r^+2*H).
  rewrite mulrDl mul1r.
  apply: lerD; first exact (ler_wpDr (mulr_ge0 (sqr_ge0 r) h0) (lexx _)).
  apply: (le_trans upper); apply: (ler_wpM2l cp).
  by rewrite lerD2r lerDl.
apply: (le_trans (ler_wpM2l (mulr_ge0 lp hp) le)).
rewrite (mulrA (L*h)) (mulrAC L h).
apply: (le_trans (ler_wpM2r v0 (ler_wpM2r hp lb))).
rewrite mulrDr lerD2l.
exact (ler_wpM2r (mulr_ge0 (sqr_ge0 r) h0) (le_trans bh c1)).
Qed.
End ThinError.
