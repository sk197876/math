(** OpenAI (2026), Lemma 5.3. The loss in passing to the larger ball. *)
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
  NearHitRates SignedBellLevel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedBellPrice.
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

Variables (z b : R).
Local Notation r := (b/z).
Local Notation A := (Z*(z^+m)^-1).
Local Notation H := (D* r).
Local Notation cost := (pow T (-deg)* E (-T)* b^+m).
Local Notation price := ((t^+24)^-1* E (-t)).

(** Source for [aer_signed_bell_price]: blueprint
    eq:ct:separated-estimate and eq:ex:threshold-cells.
    The exponent in Proposition 4.3 pays for the
    change of volume, the Lipschitz constant, the
    increase of the allowance and the final factor. *)
Theorem aer_signed_bell_price :
  0 < t -> 256 <= L t -> 2* Z* D <= t ->
  0 < z -> 0 < b -> r <= E (26* L t) ->
  A* H* cost <= price/2.
Proof.
move=> tp high K zp bp upper.
have [T1 _ lo _ _] := @aer_signed_bell_level R t tp high.
have Tp := lt_le_trans ltr01 T1.
have rn := divr_ge0 (ltW bp) (ltW zp).
have eqn : 2*(A* H* cost) = 2* Z* D* r^+m.+1*(pow T (-deg)* E (-T)).
  by rewrite exprS exprMn exprVn; ring.
rewrite ler_pdivlMr // [(_*_*_)*2]mulrC eqn.
have cp : 0 <= 2* Z* D.
  apply: mulr_ge0; first exact (mulr_ge0 (ler0n R 2) (real_power_nonnegative _ _)).
  exact (mulr_ge0 (ler0n R 4) (ltW (real_exponential_positive laws 1))).
have eq1 := real_exponential_logarithm laws tp.
have pos := ltW (real_exponential_positive laws (26* L t)).
have cmp := ler_pM cp (exprn_ge0 m.+1 rn) K (lerXn2r m.+1 rn pos upper).
have paid : 0 <= pow T (-deg)* E (-T) :=
  mulr_ge0 (real_power_nonnegative _ _) (ltW (real_exponential_positive laws _)).
apply: (le_trans (ler_wpM2r paid cmp)).
have eq2 : (t^+24)^-1 = E (-(24* L t)).
  by rewrite real_exponential_negative_inverse real_exponential_natural_multiple eq1.
rewrite eq2 (real_power_positive_base _ Tp) -real_exponential_natural_multiple
  -{1}eq1 -!(real_exponential_add laws) real_exponential_order.
have pn : 1 <= (m.+1%:R:R) by rewrite ler1n.
have fn := ltW (lt_le_trans ltr01 pn).
have bound := ler_wpM2l fn lo.
have extra := ler_wpM2r (ltac:(by lra) : 0 <= L t) pn.
have dg : deg = 100*(m.+1%:R:R) by rewrite natrM.
by rewrite dg; nra.
Qed.

(** Source for [aer_signed_bell_remainder]: blueprint
    eq:ex:threshold-cells. The same t suffices for
    every radius z in the specified interval. *)
Lemma aer_signed_bell_remainder (B : R) :
  0 < t -> 256 <= L t -> 4*2^+m* B <= t -> t <= r ->
  2* err r*(B* E (-t)) <= price/2.
Proof.
move=> tp high cap big.
have [_ _ _ _ gap] := @aer_signed_bell_level R t tp high.
have eqn : 2* err r*(B* E (-t))*2 = 4*2^+m* B* E (-(r^+2/4))* E (-t) by ring.
rewrite ler_pdivlMr // eqn ler_pM2r ?(real_exponential_positive laws) //.
apply: (le_trans (ler_wpM2r (ltW (real_exponential_positive laws _)) cap)).
have eq2 : (t^+24)^-1 = E (-(24* L t)).
  by rewrite real_exponential_negative_inverse real_exponential_natural_multiple
    (real_exponential_logarithm laws tp).
rewrite eq2 -{1}(real_exponential_logarithm laws tp)
  -(real_exponential_add laws) real_exponential_order.
have step := lerXn2r 2 (ltW tp) (le_trans (ltW tp) big) big.
have tn : 1 <= t by nra.
have sq := ler_peMr (ltW tp) tn.
by rewrite expr2 in step *; nra.
Qed.
End SignedBellPrice.
