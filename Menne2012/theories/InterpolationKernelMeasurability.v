(** Menne (2012), proof of Lemma 6.1. The truncated
    order-one kernels occurring in O'Neil's convolution
    estimate are measurable for the product and section
    measures of the original averaging domain. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import EuclideanInnerProduct InnerMetric InnerNorm MetricClosedBalls MetricPairDistance
  EuclideanLebesgueDimensions EuclideanLebesgueHaar RealMetricBackground
  RealPower EssentialKernelRadialPowerIntegral TopologicalBorel TopologicalProductMaps
  BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct CharacteristicBorel CharacteristicFunctionUP
  CharacteristicFunctionSealed BorelRegularRestriction ProductBorelRegularity MeasureUP MeasureRestriction
  ProductMeasure MeasurableFunctionUP SummableRealFunctionUP.
From GT2001 Require Import PotentialKernelPower PotentialRadialMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationKernelMeasurability.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (real_line_metric R).
Local Notation XX := [the topologicalType of (X*X)%type].
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (U : set X) (f : X -> Y).
Local Notation mu := (measure_restrict Leb U).
Local Notation hmu := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Local Notation nu := (product_measure hmu hmu).
Local Notation distance z := (mdist z.1 z.2).
Local Notation K := (fun z : X*X => (real_power (inner_norm IP (z.1-z.2)) (1-m%:R) : Y)).
Local Notation near r := (@essential_kernel_ball_power_integrand R m (1-m%:R) r).
Local Notation inner r := (fun z : X*X => (near r (z.1-z.2) : Y)).
Local Notation outer r := (fun z : X*X => (K z-inner r z : Y)).

Lemma menne_6_1_truncated_kernel_borel (r : R) :
  is_borel_function (inner r) /\ is_borel_function (outer r).
Proof.
pose S := [set z : X*X | 0 < inner_norm IP (z.1-z.2) <= r].
have same : S = (fun z : X*X => (distance z : Y)) @^-1`
    (@metric_closed_ball R Y 0 r `\` [set (0:Y)]).
  apply/seteqP; split=> z.
  - move=> /andP[positive upper]; rewrite /preimage /mkset.
    split.
    + rewrite /metric_closed_ball /mkset real_line_metric_distanceE sub0r normrN (ger0_norm (mdist_ge0 _ _)).
      by rewrite inner_metric_distanceE.
    by move=> zero; move: positive; rewrite -inner_metric_distanceE zero ltxx.
  move=> [in_closed not_zero].
  rewrite /S /mkset -inner_metric_distanceE; apply/andP; split.
  - by rewrite lt_neqAle eq_sym mdist_ge0 andbT; apply/eqP.
  by move: in_closed; rewrite /metric_closed_ball /mkset real_line_metric_distanceE sub0r normrN (ger0_norm (mdist_ge0 _ _)).
have borel_S : borel_set S.
  rewrite same.
  apply: (@borel_function_preimage XX Y _ (continuous_borel_function (@metric_pair_distance_continuous R X))).
  apply: borel_set_difference; first exact: closed_borel_set (@metric_closed_ball_closed R Y 0 r).
  apply: closed_borel_set.
  exact: accessible_closed_set1 (hausdorff_accessible (@metric_hausdorff R Y)) 0.
pose indicator A := @CharacteristicFunction.value R XX A.
have chip A : is_characteristic_function A (indicator A) := @CharacteristicFunction.laws R XX A.
have product_borel A : borel_set A -> is_borel_function (fun z : X*X => (K z*indicator A z : Y)).
  move=> borel_A.
  exact: (@borel_finite_real_product R XX _ _ (@gt_7_12_order_one_kernel_borel R m)
    ((@borel_iff_characteristic_borel R XX A).1 borel_A)).
have inner_eq : inner r = (fun z : X*X => (K z*indicator S z : Y)).
  apply: funext=> z; case: (boolP (0 < inner_norm IP (z.1-z.2) <= r))=> hz.
  - by rewrite /essential_kernel_ball_power_integrand hz (characteristic_on_set (chip S) hz) mulr1.
  have off : ~ S z by move=> h; rewrite /S /mkset (negbTE hz) in h.
  by rewrite /essential_kernel_ball_power_integrand (negbTE hz) (characteristic_off_set (chip S) off) mulr0.
have outer_eq : outer r = (fun z : X*X => (K z*indicator (~` S) z : Y)).
  apply: funext=> z.
  change (K z-inner r z = K z*indicator (~` S) z).
  rewrite inner_eq.
  case: (pselect (S z))=> hz.
  - have outside : ~ (~` S) z by move=> h; exact: h hz.
    by rewrite (characteristic_on_set (chip S) hz) (characteristic_off_set (chip (~` S)) outside) mulr1 subrr mulr0.
  by rewrite (characteristic_off_set (chip S) hz) (characteristic_on_set (chip (~` S)) hz) mulr1 mulr0 subr0.
by rewrite inner_eq outer_eq; split; apply: product_borel=> //; exact: borel_set_complement borel_S.
Qed.

Theorem menne_6_1_convolution_measurable :
  borel_set U -> is_borel_function f ->
  (forall r, is_measure_measurable_function nu (real_total_integrand (fun z : X*X => f z.2*inner r z))) /\
  (forall r x, is_measure_measurable_function mu (real_total_integrand (fun y : X => f y*outer r (x,y)))).
Proof.
move=> borel_U borel_f.
have reg_mu := @borel_regular_restrict_borel R X Leb (euclidean_lebesgue_is_measure R m)
  (euclidean_lebesgue_borel_regular R m) U borel_U.
have [base open_base] := @euclidean_countable_open_base R m.
have reg_nu := @product_measure_borel_regular R X X mu mu hmu hmu base base open_base open_base reg_mu reg_mu.
split.
- move=> r; apply: (@gt_7_14_borel_integrand R XX nu (product_measure_is_measure hmu hmu) reg_nu).
  apply: borel_finite_real_product; last exact: (menne_6_1_truncated_kernel_borel r).1.
  exact: (@borel_function_composition XX X Y (fun z : X*X => z.2) f
    (continuous_borel_function (@second_projection_continuous X X)) borel_f).
move=> r x; apply: (@gt_7_14_borel_integrand R X mu hmu reg_mu).
apply: borel_finite_real_product=> //.
have continuous_pair : continuous (fun y : X => (x,y)).
  by apply: topological_pair_continuous; [exact: cst_continuous|move=> y; exact: cvg_id].
exact: (@borel_function_composition X XX Y (fun y => (x,y)) (outer r)
  (continuous_borel_function continuous_pair) (menne_6_1_truncated_kernel_borel r).2).
Qed.

End InterpolationKernelMeasurability.
