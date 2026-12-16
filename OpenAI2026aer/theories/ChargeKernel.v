(** OpenAI (2026), Lemma 6.4. Bounds for the Euclidean Gaussian. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP
  CoveringFamilyLaws EuclideanMetricSeparability MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralComparison PartialExtendedOrderLoci
  MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP SummableRealArithmetic
  StieltjesDistributionFunction RealTotalCharacteristicBounds TopologicalBorel
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureCharacteristicIntegral
  RealMetricBackground MetricProductBackground MetricSubsetBackground
  InnerNormedTopology RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP.
From OpenAI2026aer Require Import GaussianKernel ContactGaussian ContactGaussianComparison ContactRoom.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChargeKernel.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation U := (@metric_open_ball R X).
Local Notation measure := (set X -> \bar R).
Local Notation V := [the metricType R of X].
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation P := (@real_power R (2* pi) (-(m%:R/2))).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation G := (fun x s => @aer_gaussian R V x s m).
Local Notation beta := (P* exp0 (-(9/2))).
Local Notation err J b := (exp0 (-(J^+2/4))* b^+m).

(** Source for [aer_charge_normalisation]: blueprint eq:pk:cc:upper. *)
Lemma aer_charge_normalisation : 0 < P.
Proof.
have pos := real_trigonometry_pi_positive (circular_trig_basic (@CircularTrigonometry.laws R)).
exact (real_power_strictly_positive _ (mulr_gt0 (ltr0n R 2) pos)).
Qed.

(** Source for [aer_charge_peak]: blueprint eq:pk:cc:upper. *)
Lemma aer_charge_peak x s y :
    0 < s -> G x s y <= P/s^+m.
Proof.
move=> sp.
have nn := ltW (divr_gt0 aer_charge_normalisation (exprn_gt0 m sp)).
rewrite /aer_gaussian.
apply: (ler_piMr nn).
rewrite -[X in _ <= X](real_exponential_zero laws) real_exponential_order oppr_le0.
exact (divr_ge0 (sqr_ge0 _) (ler0n R 2)).
Qed.

(** Source for [aer_charge_near]: blueprint eq:pk:cc:lower.
    Keep the value of the Gaussian at three times the
    scale in the estimate of the derivative balls. *)
Lemma aer_charge_near x s y :
    0 < s -> B x (3* s) y -> beta/s^+m <= G x s y.
Proof.
move=> sp close.
have le : mdist x y/s <= 3 by rewrite ler_pdivrMr.
have sq := lerXn2r 2 (divr_ge0 (mdist_ge0 x y) (ltW sp)) (ler0n R 3) le.
have nn := ltW (divr_gt0 aer_charge_normalisation (exprn_gt0 m sp)).
rewrite /aer_gaussian mulrAC.
apply: (ler_wpM2l nn).
by rewrite real_exponential_order; move: sq; lra.
Qed.

(** Source for [aer_charge_central]: blueprint eq:pk:cc:compare.
    Write the Euclidean kernel as a function of the
    difference, for comparison with the periodic sum. *)
Lemma aer_charge_central x s y : G x s y = G 0 s (x-y).
Proof. by rewrite /aer_gaussian aer_contact_difference_distance. Qed.

(** Source for [aer_charge_compare]: blueprint eq:pk:cc:compare.
    In the estimate on the complement use the ratio of
    scales with square two. *)
Lemma aer_charge_compare (x : X) (s J b : R) y :
    0 < s -> 0 < J -> 0 < b -> b^+2 = 2 ->
    G x s y <= P/s^+m * chi (U x (J* s)) y + err J b * G x (b* s) y.
Proof.
move=> sp jp bp sq.
have tp := mulr_gt0 bp sp.
case: (pselect (U x (J* s) y))=> inside.
- rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) inside) mulr1.
  apply: le_trans (@aer_charge_peak x s y sp) _; rewrite lerDl.
  exact (ltW (mulr_gt0 (mulr_gt0 (real_exponential_positive laws _) (exprn_gt0 m bp))
    (@aer_gaussian_positive R V x _ m tp y))).
rewrite (characteristic_off_set (@CharacteristicFunction.laws R X _) inside) mulr0 add0r.
have outside : J <= mdist x y/s.
  by rewrite ler_pdivlMr // leNgt; apply/negP.
have large := lerXn2r 2 (ltW jp) (le_trans (ltW jp) outside) outside.
have eqn : (mdist x y/(b* s))^+2 = (mdist x y/s)^+2/2.
  rewrite -[X in _ = _/X]sq.
  by field; rewrite ?(gt_eqF sp) ?(gt_eqF bp).
rewrite (aer_charge_central x s y) (aer_charge_central x (b* s) y).
have cmp := @aer_contact_gaussian_comparison R m (x-y) (x-y)
  s (b* s) (-(J^+2/4)) sp tp.
rewrite mulfK ?(gt_eqF sp) // in cmp.
apply: cmp; rewrite aer_contact_difference_distance eqn.
by move: large; lra.
Qed.
End ChargeKernel.
