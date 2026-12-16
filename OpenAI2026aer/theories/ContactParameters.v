(** OpenAI (2026), proof of Proposition 4.3.
    Scale and counting estimates for the stopping tests. *)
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

Section Parameters.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation a := (@aer_separation_bottom R).
Local Notation rho N T r := (r/pow T (4*N)).

(** Source for [aer_contact_bin_constant]: blueprint eq:ct:stopping-q.
    This constant works for every node of the recursion. *)
Definition aer_contact_bin_constant := 1+(L (2 : R))^-1.

Local Lemma logtwo : 0 < L (2 : R).
Proof.
have two : 0 < (2 : R) := ltr0n R 2.
have one : 0 < (1 : R) := ltr01.
rewrite ltNge -real_logarithm_one real_logarithm_order // -ltNge.
exact (ltr1n R 2).
Qed.

(** Source for [aer_contact_bin_constant_positive]: eq:ct:stopping-q. *)
Lemma aer_contact_bin_constant_positive : 0 < aer_contact_bin_constant.
Proof. by apply: addr_gt0; rewrite ?invr_gt0 ?logtwo ?ltr01. Qed.

(** Source for [aer_contact_power_le]: blueprint eq:ct:recursion-parameters. *)
Lemma aer_contact_power_le (T x y : R) :
    1 <= T -> x <= y -> pow T x <= pow T y.
Proof.
move=> t1 xy; have tp := lt_le_trans ltr01 t1.
have log : 0 <= L T by rewrite -real_logarithm_one real_logarithm_order ?ltr01.
rewrite !(real_power_positive_base _ tp) real_exponential_order.
exact (ler_wpM2r log xy).
Qed.

(** Source for [aer_contact_power_square]: blueprint eq:ct:recursion-parameters. *)
Lemma aer_contact_power_square (T : R) : 0 < T -> pow T 2 = T^+2.
Proof.
move=> tp; rewrite (real_power_positive_base _ tp).
by rewrite real_exponential_natural_multiple (real_exponential_logarithm laws tp).
Qed.

(** Source for [aer_contact_scale_interval]: blueprint
    eq:ct:recursion-parameters and eq:ct:stopping-q.
    The large node case gives a nonempty interval. Its
    length on the logarithmic scale is at most T. *)
Lemma aer_contact_scale_interval (N b T r : R) :
    0 <= N -> 0 <= b -> 1 <= T -> r <= 1 ->
    pow T (10*N) * a b T < r ->
    0 < a b T /\ a b T < rho N T r /\ rho N T r <= r /\
    1+L (rho N T r / a b T)/L 2 <= aer_contact_bin_constant*E (L T).
Proof.
move=> np bp t1 r1 large.
have tp := lt_le_trans ltr01 t1.
have ap : 0 < a b T := real_exponential_positive laws _.
have pos := real_power_strictly_positive (4*N) tp.
have less : a b T < rho N T r.
  rewrite ltr_pdivlMr // mulrC; apply: (le_lt_trans _ large).
  apply: (ler_wpM2r (ltW ap)); apply: (aer_contact_power_le t1); by lra.
have rp := lt_trans (mulr_gt0 (real_power_strictly_positive _ tp) ap) large.
have upper : rho N T r <= r.
  rewrite ler_pdivrMr //; apply: (ler_peMr (ltW rp)).
  rewrite -[leLHS](@real_power_zero_exponent R T).
  by apply: (aer_contact_power_le t1); lra.
split=> //; split=> //; split=> //.
have price : 1 <= E T*a b T.
  rewrite /a -(real_exponential_add laws)
    -[leLHS](real_exponential_zero laws) real_exponential_order; by lra.
have height : L (rho N T r / a b T) <= T.
  have pos' := divr_gt0 (lt_trans ap less) ap.
  rewrite -real_exponential_order (real_exponential_logarithm laws pos')
    ler_pdivrMr //.
  exact (le_trans (le_trans upper r1) price).
rewrite /aer_contact_bin_constant (real_exponential_logarithm laws tp)
  [leRHS]mulrDl [1*T]mul1r.
have inv : 0 <= (L (2 : R))^-1 by rewrite invr_ge0; exact (ltW logtwo).
apply: lerD; first exact t1.
rewrite [leRHS]mulrC; exact (ler_wpM2r inv height).
Qed.

(** Source for [aer_contact_scale_room]: blueprint eq:ct:bad-total.
    Throughout the contact interval the ball used to
    charge a good centre fits in a fourth of the node radius. *)
Lemma aer_contact_scale_room (N T r s : R) :
    1 <= N -> 4 <= T -> 0 <= r -> 0 <= s -> s <= rho N T r ->
    L T*s <= r/4.
Proof.
move=> n1 t4 rp sp sr.
have tp : 0 < T by lra.
have t1 : 1 <= T by lra.
have log : L T <= T.
  by have := real_exponential_tangent laws (L T);
    rewrite (real_exponential_logarithm laws tp); lra.
apply: (le_trans (ler_wpM2r sp log)).
apply: (le_trans (ler_wpM2l (ltW tp) sr)).
rewrite mulrA ler_pdivrMr ?real_power_strictly_positive //.
have bound : 4*T <= pow T (4*N).
  apply: (le_trans (ler_wpM2r (ltW tp) t4)).
  rewrite -expr2 -(aer_contact_power_square tp).
  by apply: (aer_contact_power_le t1); lra.
rewrite [T*r]mulrC [r*_ * _]mulrAC -mulrA.
by apply: (ler_wpM2l rp); rewrite ler_pdivlMr ?ltr0n // mulrC.
Qed.

(** Source for [aer_contact_localisation_ratio]: blueprint
    eq:ct:stopping-q, the scale condition for Lemma 4.2.
    Here eta is the inverse Nth power of T. *)
Lemma aer_contact_localisation_ratio (N T r c : R) :
    2 <= N -> 1 <= T -> 0 < r -> 0 < c -> c^-1 <= T ->
    rho N T r / r <= c*(pow T N)^-2/T^+2.
Proof.
move=> n2 t1 rp cp ct.
have tp := lt_le_trans ltr01 t1.
have high : T*((pow T N)^+2*T^+2) <= pow T (4*N).
  rewrite -(aer_contact_power_square tp) !(real_power_positive_base _ tp)
    -real_exponential_natural_multiple -[T in T * _ <= _]
      (real_exponential_logarithm laws tp)
    -!(real_exponential_add laws) real_exponential_order.
  have log : 0 <= L T by rewrite -real_logarithm_one real_logarithm_order ?ltr01.
  by have := ler_wpM2r log n2; nra.
rewrite mulrAC divff ?gt_eqF // mul1r -mulrA -invfM.
have left := real_power_strictly_positive (4*N) tp.
have price := mulr_gt0 (exprn_gt0 2 (real_power_strictly_positive N tp))
  (exprn_gt0 2 tp).
have inv : 0 < c^-1 by rewrite invr_gt0.
rewrite -[c]invrK -invfM (lef_pV2 left (mulr_gt0 inv price)).
exact (le_trans (ler_wpM2r (ltW price) ct) high).
Qed.
End Parameters.
