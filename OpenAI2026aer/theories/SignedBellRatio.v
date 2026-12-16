(** OpenAI (2026), Lemma 5.3. Comparison of the radii in the band. *)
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

Section SignedBellRatio.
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

Variables s z : R.
Local Notation b := (32* t* s).

(** Source for [aer_signed_bell_ratio]: blueprint
    eq:ex:threshold-cells. The largest loss is at
    the lower endpoint of the range of radii. *)
Theorem aer_signed_bell_ratio :
  32 <= t -> 0 < s -> s/t^+24 <= z <= s ->
  [ /\ 0 < z, z <= b, t <= b/z & b/z <= E (26* L t) ].
Proof.
move=> high sp /andP[lo hi].
have tp : 0 < t by lra.
have gt := exprn_gt0 24 tp.
have zp := lt_le_trans (divr_gt0 sp gt) lo.
have ub : s/z <= t^+24.
  by rewrite ler_pdivrMr // mulrC -ler_pdivrMr.
have lb : 1 <= s/z by rewrite ler_pdivlMr // mul1r.
have eqn : b/z = 32* t*(s/z) by ring.
have big : t <= b/z.
  rewrite eqn.
  have price := mulr_ge0 (ler0n R 32) (ltW tp).
  by apply: (le_trans _ (ler_peMr price lb)); lra.
have one : 1 <= b/z by lra.
rewrite ler_pdivlMr // mul1r in one.
split=> //.
rewrite eqn real_exponential_natural_multiple (real_exponential_logarithm laws tp).
apply: (le_trans (ler_pM (mulr_ge0 (ler0n R 32) (ltW tp))
  (divr_ge0 (ltW sp) (ltW zp)) (ler_wpM2r (ltW tp) high) ub)).
by rewrite -expr2 -exprD.
Qed.
End SignedBellRatio.
