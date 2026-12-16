(** Menne (2012), Lemma 7.8, p. 42.
    The affine pullback used before smoothing has the Lebesgue
    change-of-variables factor in the finite-exponent norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanLebesgueDimensions
  RealNormUP NormMetric EuclideanInnerProduct
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasurableFunctionUP
  SummableRealFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition PartialNormPower
  MeasureLpNorm MeasureLpPowerIntegral ExtendedPositivePower RealPower.
From Menne2012 Require Import AdjointContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointContractionLp.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (Y : lmodType R) (NY : Y -> R) (hNY : is_real_norm NY).
Local Notation TY := (real_norm_metric_space hNY).
Variables (a : X) (s p : R).
Variable u : X -> Y.
Local Notation pull := (@menne_adjoint_contraction_source R m a s).
Local Notation f := (partial_function_total (u : X -> TY)).
Local Notation g := (partial_function_total (fun x : X => (u (pull x) : TY))).

Theorem menne_adjoint_contraction_lp_norm (b : R) :
  0 < s -> 1 <= p -> 0 <= b ->
  is_measure_measurable_function Leb f ->
  measure_lp_norm Leb NY p f = b%:E ->
  is_measure_measurable_function Leb g /\
  measure_lp_norm Leb NY p g = (real_power (s^+m) p^-1 * b)%:E.
Proof.
move=> hs hp hb hf hNorm.
have hp0 : 0 < p := lt_le_trans ltr01 hp.
have hpI : 0 < p^-1 by rewrite invr_gt0.
have hsM : 0 < s^+m := exprn_gt0 m hs.
have hg := @menne_adjoint_contraction_measurable R m a s [the topologicalType of TY]
  u hs hf.
have hP := @measure_power_integral_from_finite_lp_norm R X Y NY hNY Leb hLeb p b f hp hf hNorm.
have hActual : is_measure_integral Leb (real_total_integrand (fun x => real_power (NY (u x)) p))
    (real_power b p)%:E.
  apply: (measure_integral_graph_equivalent _ hP)=> x z.
  rewrite /partial_norm_power real_total_integrand_graph /=; split.
  - move=> [y [hy hz]]; change (u x = y) in hy.
    by rewrite -hy in hz.
  - by move=> hz; exists (u x : TY).
have hC := @menne_adjoint_contraction_integral R m a s
  (fun x => real_power (NY (u x)) p) (real_power b p) hs hActual.
have hGI : is_measure_integral Leb (partial_norm_power NY p g) (s^+m * real_power b p)%:E.
  apply: (measure_integral_graph_equivalent _ hC)=> x z.
  rewrite /partial_norm_power real_total_integrand_graph /=; split.
  - by move=> hz; exists (u (pull x) : TY).
  - move=> [y [hy hz]]; change (u (pull x) = y) in hy.
    by rewrite -hy in hz.
split; first exact hg.
rewrite (@measure_lp_norm_of_integral R X Y NY hNY Leb p g _ hLeb hp hg hGI) /extended_positive_power /=.
rewrite real_power_product ?real_power_nonnegative ?ltW //.
by rewrite real_power_root_cancel.
Qed.
End AdjointContractionLp.
