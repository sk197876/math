(** OpenAI (2026), Lemma 5.3. The parameter in the separated estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls.
From OpenAI2026aer Require Import GaussianKernel GaussianRadius GaussianTail
  NearHitRates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedBellLevel.
Variables (R : realType) (m : nat).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (pow (2* pi) (-(m%:R/2))).
Local Notation c := (@aer_far_coefficient R).
Local Notation deg := ((100* m.+1)%N%:R : R).
Local Notation D := (4* E 1).
Variable t : R.
Local Notation T := (t-16* L t).
Local Notation err u := (2^+m* E (-(u^+2/4))).

(** Source for [aer_signed_bell_level]: blueprint
    eq:ex:threshold-cells. The new mass allowance is
    t to the sixteenth power times exp(-t). *)
Lemma aer_signed_bell_level :
    0 < t -> 256 <= L t ->
    [ /\ 1 <= T, T <= t, 3* L t/4 <= L T, c T <= 1 &
      2*(L t)^+2 <= t ].
Proof.
move=> tp high.
have ln : 0 <= L t by lra.
have step := @real_exponential_power_lower R 3 (L t) (ltac:(by [])) ln.
rewrite (real_exponential_logarithm laws tp) in step.
have room : 2*(L t)^+2 <= t.
  have price := ler_wpM2r (sqr_ge0 (L t)) high.
  by rewrite !exprS !expr0 in step price *; nra.
have half : t/2 <= T.
  by have := ler_wpM2r ln high; nra.
have T1 : 1 <= T by nra.
have Tp := lt_le_trans ltr01 T1.
have sub : T <= t by lra.
have lo : 3* L t/4 <= L T.
  rewrite -real_exponential_order (real_exponential_logarithm laws Tp).
  apply: (le_trans _ half).
  rewrite ler_pdivlMr //.
  have le : 2 <= E (L t/4) by have := real_exponential_tangent laws (L t/4); lra.
  apply: (le_trans (ler_wpM2l (ltW (real_exponential_positive laws _)) le)).
  by rewrite -(real_exponential_add laws) (ltac:(by field) : 3* L t/4+L t/4 = L t)
    (real_exponential_logarithm laws tp).
have hi : L T <= L t by rewrite real_logarithm_order.
have q := lerXn2r 2 (ltac:(by lra) : 0 <= L T) ln hi.
split=> //.
by rewrite /aer_far_coefficient ler_pdivrMr // mul1r; lra.
Qed.
End SignedBellLevel.
