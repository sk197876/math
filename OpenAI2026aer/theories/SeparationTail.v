(** OpenAI (2026), Proposition 4.3. The Gaussian tail in
    the two estimates on cells. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP RealMetricBackground
  InnerMetric InnerNorm GrassmannAbbreviations EuclideanInnerProduct Hom.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationEnvelope GaussianKernel GaussianField GaussianCutoff GaussianTail
  NearHitDecay GaussianTransition.

From OpenAI2026aer Require Import NearHitTail.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationTail.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variable m : nat.
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (pow (2*pi) (-(m%:R/2))).


(** Source for [aer_separation_tail]: blueprint
    eq:ct:child-contact-bound and eq:ct:nearhit-scalar.
    The norm of the action includes the whole mass M.
    The same bound applies at every scale above the floor. *)
Lemma aer_separation_tail (T N d r s A M : R) :
  1 <= T -> 402 <= L T -> 0 <= A -> 16*(A*Z*5) <= L T ->
  N+1 <= L T -> 4*(2+m%:R+1+1) <= T ->
  0 <= d -> 0 <= r <= 1 -> E (-T) <= s ->
  0 <= M -> M <= d*r^+m*E (2*T) ->
  A*M*aer_gaussian_tail m (T*s) s <= pow T (-N)/16*d.
Proof.
move=> t1 big an ok size t4 dn span low mn total.
have tail := @aer_near_hit_tail R m T A 2 N d r s M t1 big an ok size t4 dn span low total.
have sp := lt_le_trans (real_exponential_positive laws _) low.
have et : 1 <= E T by have := real_exponential_tangent laws T; lra.
have hp := ltW (aer_gaussian_tail_positive m (T*s) sp).
rewrite mulrAC; apply: le_trans tail.
exact (ler_wpM2r mn (ler_wpM2r hp (ler_peMr an et))).
Qed.
End SeparationTail.
