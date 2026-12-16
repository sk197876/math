(** OpenAI (2026), proof of Proposition 4.3.
    The envelope at the top of the stopping interval. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SeparationEnvelope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section TopDensity.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation env := (@aer_separation_envelope R).
Local Notation eps := (@aer_separation_epsilon R).
Local Notation rho N T r := (r/pow T (4*N)).

Variables J T : R.

(** Source for [aer_contact_envelope_positive]: blueprint
    eq:ct:recursion-parameters. *)
Lemma aer_contact_envelope_positive i u : 0 < env J T i u.
Proof. exact (real_exponential_positive laws _). Qed.

Hypothesis t1 : 1 <= T.
Let tp := lt_le_trans ltr01 t1.

Local Lemma epsilon : 0 <= eps T.
Proof.
have log : 0 <= L T by rewrite -real_logarithm_one real_logarithm_order ?ltr01.
exact (divr_ge0 (exprn_ge0 _ log) (ltW tp)).
Qed.

(** Source for [aer_contact_envelope_antitone]: blueprint eq:ct:contact-envelope.
    This is the monotonicity needed in the stopping tests. *)
Lemma aer_contact_envelope_antitone i u w :
    0 < u -> u <= w -> env J T i w <= env J T i u.
Proof.
move=> up uw.
have wp := lt_le_trans up uw.
have le : L u <= L w by rewrite real_logarithm_order.
rewrite /env real_exponential_order lerD2l lerN2.
exact (ler_wpM2l (addr_ge0 (ler0n R 2) epsilon) le).
Qed.

(** Source for [aer_contact_energy_antitone]: blueprint eq:ct:nearhit-surplus.
    Multiplication by the square of the radius still leaves
    a nonincreasing function. *)
Lemma aer_contact_energy_antitone i u w :
    0 < u -> u <= w -> w^+2 * env J T i w <= u^+2 * env J T i u.
Proof.
move=> up uw.
have wp := lt_le_trans up uw.
have le : L u <= L w by rewrite real_logarithm_order.
have eq v (vp : 0 < v) : v^+2 * env J T i v =
    E (J*i.+1%:R*L T - T - eps T * L v).
  rewrite /env -[v in v^+2](real_exponential_logarithm laws vp)
    -real_exponential_natural_multiple -(real_exponential_add laws).
  by congr (E _); ring.
rewrite (@eq w wp) (@eq u up) real_exponential_order lerD2l lerN2.
exact (ler_wpM2l epsilon le).
Qed.

Variable n : nat.
Variable N : R.
Hypothesis growth : 4*N*n%:R+1 <= J.

(** Source for [aer_contact_envelope_gain]: blueprint eq:ct:J-choice.
    The gain from increasing the index pays for the full
    volume ratio between the node and the stopping scale. *)
Lemma aer_contact_envelope_gain i r :
    T * (pow T (4*N))^+n * env J T i r <= env J T i.+1 r.
Proof.
have log : 0 <= L T by rewrite -real_logarithm_one real_logarithm_order ?ltr01.
have price := ler_wpM2r log growth.
rewrite /env (real_power_positive_base _ tp)
  -real_exponential_natural_multiple -[T in T * _ * _ <= _]
    (real_exponential_logarithm laws tp)
  -!(real_exponential_add laws) real_exponential_order
  -[i.+2%:R]natr1.
by nra.
Qed.

(** Source for [aer_contact_top_density]: blueprint eq:ct:contact-envelope.
    Here p bounds the ratio of the top scale to s. Hence
    p can be taken equal to sixteen throughout the top
    interval and equal to one at its upper endpoint. *)
Lemma aer_contact_top_density (M C r s p : R) i :
    0 <= M -> 0 <= C -> 0 < s -> s <= r -> rho N T r <= p*s ->
    (s^+n)^-1 * M * (C*r^+n * env J T i r) <=
      M*C * p^+n / T * env J T i.+1 s.
Proof.
move=> mp cp sp sr high.
have rp := lt_le_trans sp sr.
have den := real_power_strictly_positive (4*N) tp.
have slope : r/s <= p * pow T (4*N).
  rewrite ler_pdivrMr // mulrAC; by rewrite ler_pdivrMr // in high.
have pos := divr_ge0 (ltW rp) (ltW sp).
have sq := lerXn2r n pos (le_trans pos slope) slope.
rewrite !exprMn exprVn in sq.
have ep := ltW (aer_contact_envelope_positive i r).
have cmp := ler_wpM2l (mulr_ge0 mp cp) (ler_wpM2r ep sq).
have first : (s^+n)^-1 * M * (C*r^+n * env J T i r) <=
    M*C * ((p^+n * (pow T (4*N))^+n)*env J T i r).
  apply: (le_trans _ cmp); rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
apply: (le_trans first).
have gain := le_trans (aer_contact_envelope_gain i r)
  (@aer_contact_envelope_antitone i.+1 s r sp sr).
have pp : 0 <= p.
  rewrite -(ler_pM2r den) mul0r; exact (le_trans pos slope).
have top := ler_wpM2l (mulr_ge0 (mulr_ge0 mp cp) (exprn_ge0 n pp)) gain.
rewrite [(_/T)*_]mulrAC ler_pdivlMr //.
apply: (le_trans _ top); rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End TopDensity.
