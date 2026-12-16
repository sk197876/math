(** OpenAI (2026), Lemma 6.2. The integral at twice the scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxTiltPrice.
Variable R : realType.

Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_flux_tilt_price]: blueprint eq:pk:flux-upper
    and eq:pk:flux-lower. The same integral w at twice
    the scale pays for the whole tilt and for its tail
    outside the witness ball. *)
Lemma aer_flux_tilt_price (w a C L L0 K : R) :
    1 <= L -> 0 <= C -> C*(L0* pow 2 (K-2)) <= L ->
    w <= L0* pow 2 (K-2)* E (-a) ->
    C* w <= L* E (-a) /\ C/L^+10* w <= E (-a)/L^+8.
Proof.
move=> l1 cn price cap.
have lp := lt_le_trans ltr01 l1.
have cost := ler_wpM2l cn cap.
rewrite mulrA in cost.
have bound := le_trans cost (ler_wpM2r (ltW (real_exponential_positive laws _)) price).
split=> //.
rewrite mulrAC ler_pdivrMr ?exprn_gt0 //.
apply: le_trans bound _.
have higher : L* L^+8 <= L^+10 by rewrite -exprS; exact (ler_weXn2l l1 (leqnSn 9)).
have eqn : E (-a)/L^+8* L^+10 = L^+10* E (-a)/L^+8.
  by rewrite mulrC mulrA.
rewrite eqn ler_pdivlMr ?exprn_gt0 //.
by rewrite mulrAC; exact (ler_wpM2r (ltW (real_exponential_positive laws _)) higher).
Qed.

(** Source for [aer_flux_scale_room]: blueprint pk:reverse.
    The whole range of polynomial dilations is available
    on a run ending a distance F below the roof. *)
Lemma aer_flux_scale_room (u t b F T : R) :
    0 < T -> Lg T <= F -> t+F < b -> u <= T ->
    u* E t < E b.
Proof.
move=> tp height gap price.
apply: le_lt_trans (ler_wpM2r (ltW (real_exponential_positive laws _)) price) _.
by rewrite -{1}(real_exponential_logarithm laws tp)
  -(real_exponential_add laws) (real_exponential_strict_order laws); lra.
Qed.
End FluxTiltPrice.
