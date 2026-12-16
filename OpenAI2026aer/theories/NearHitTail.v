(** OpenAI (2026), Proposition 4.3. The mass of the part of the
    Gaussian error outside T scales. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP RealMetricBackground
  InnerMetric InnerNorm GrassmannAbbreviations EuclideanInnerProduct Hom.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationEnvelope GaussianKernel GaussianField GaussianCutoff GaussianTail
  NearHitDecay GaussianTransition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section NearHitTail.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variable m : nat.
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (pow (2*pi) (-(m%:R/2))).

(** Source for [aer_near_hit_inverse]: blueprint ct:separated,
    after eq:ct:nearhit-bank. Both the scale and the radius
    of the node exceed exp(-T). *)
Lemma aer_near_hit_inverse (s T : R) :
  E (-T) <= s -> s^-1 <= E T.
Proof.
move=> low.
have ep := real_exponential_positive laws (-T).
have sp := lt_le_trans ep low.
have eqn : (E (-T))^-1 = E T by rewrite real_exponential_negative_inverse invrK.
by rewrite -eqn lef_pV2.
Qed.

(** Source for [aer_near_hit_tail]: blueprint eq:ct:nearhit-bank.
    The factor exp(T) pays for the differential of the spatial
    cut-off. The exponent D bounds the mass of the node. *)
Theorem aer_near_hit_tail (T A D N d r s M : R) :
  1 <= T -> 402 <= L T -> 0 <= A -> 16*(A*Z*5) <= L T ->
  N+1 <= L T -> 4*(D+m%:R+1+1) <= T ->
  0 <= d -> 0 <= r <= 1 -> E (-T) <= s ->
  M <= d*r^+m*E (D*T) ->
  A*E T*aer_gaussian_tail m (T*s) s*M <= pow T (-N)/16*d.
Proof.
move=> t1 big an at' high dt dn /andP[rn r1] low total.
have sp := lt_le_trans (real_exponential_positive laws _) low.
have zn := real_power_nonnegative (2*pi) (-(m%:R/2)).
have tail := @aer_near_hit_tail_decay R T (A*Z*5) (D+m%:R+1) N
  t1 big (mulr_ge0 (mulr_ge0 an zn) (ler0n R 5)) at' high dt.
have mt : M <= d*E (D*T).
  apply: (le_trans total).
  apply: (ler_wpM2r (ltW (real_exponential_positive laws _))).
  by apply: ler_piMr dn _; rewrite exprn_ile1.
have inv : (s^+m)^-1 <= E (m%:R*T).
  rewrite -exprVn real_exponential_natural_multiple.
  have sn : 0 <= s^-1 by rewrite invr_ge0 ltW.
  exact (lerXn2r m sn (ltW (real_exponential_positive laws _))
    (aer_near_hit_inverse low)).
have en := ltW (real_exponential_positive laws T).
have tn := ltW (aer_gaussian_tail_positive m (T*s) sp).
apply: (le_trans (ler_wpM2l (mulr_ge0 (mulr_ge0 an en) tn) mt)).
rewrite /aer_gaussian_tail mulfK ?gt_eqF //.
have pn := ltW (real_exponential_positive laws (-(T^+2/4))).
have cost := ler_wpM2r (mulr_ge0 (ler0n R 5) pn) (ler_wpM2l zn inv).
apply: (le_trans (ler_wpM2r (mulr_ge0 dn (ltW (real_exponential_positive laws _)))
  (ler_wpM2l (mulr_ge0 an en) cost))).
apply: (le_trans _ (ler_wpM2r dn tail)).
have eqn : (D+m%:R+1)*T-T^+2/4 = D*T+(m%:R*T+T)+ -(T^+2/4) by ring.
rewrite eqn !(real_exponential_add laws).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End NearHitTail.
