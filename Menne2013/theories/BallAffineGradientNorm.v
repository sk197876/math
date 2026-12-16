(** Menne (2013), Theorem 3.2, p. 722. The power of the
    radius in the gradient norm is exactly the same as
    in the norm of the represented divergence load. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm InnerMetric RealNormUP NormMetric MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureLpNorm MeasureLpPowerIntegral MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialNormPower ExtendedPositivePower
  RealPower SummableRealFunctionUP.
From Giusti2003 Require Import InteriorAffineBallMeasure.
From Menne2013 Require Import BallAffineIntegralTransport.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallAffineGradientNorm.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (a : X) (r : R).
Hypothesis hr : 0 < r.
Local Notation f := (@giusti_10_35_ball_coordinate R m a r).
Local Notation g := (@giusti_10_35_ball_coordinate_inverse R m a r).
Local Notation B := [set x : T | NX (x-(0:T)) < 1].
Local Notation U := [set x : T | NX (x-a) < r].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W h b := (is_measure_integral (mu W) (real_total_integrand h) b%:E).
Local Notation c := (r^+m).
Variables (V : lmodType R) (N : V -> R).
Hypothesis hN : is_real_norm N.
Local Notation E := (real_norm_metric_space hN).
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation M W F := (is_measure_measurable_function (mu W) (partial_function_total (F : T -> E))).
Local Notation L W F := (measure_lp_norm (mu W) N p (partial_function_total (F : T -> E))).
Local Notation Q F := (fun x : T => real_power (N (F x)) p).

Local Lemma power_norm_graph (F : T -> E) x z :
  partial_function_graph (partial_norm_power N p (partial_function_total F)) x z <->
  partial_function_graph (real_total_integrand (Q F)) x z.
Proof.
rewrite real_total_integrand_graph /partial_norm_power /=.
split.
- move=> [w [hw hz]]; change (F x=w) in hw; by rewrite hw.
by move=> hz; exists (F x).
Qed.

Local Lemma affine_scaled_lp (S W : set T) (tau : T -> T) d (F : T -> E) b :
  0 <= d -> M S F -> M W (fun x => F (tau x)) -> L S F=b%:E ->
  (forall h i, I S h i -> I W (fun x => h (tau x)) (d*i)) ->
  L W (fun x => F (tau x)) = (real_power d p^-1*b)%:E.
Proof.
move=> hd hS hW hb hInt.
have hPower := @measure_power_integral_from_finite_lp_norm R T V N hN (mu S) (hm S)
  p b (partial_function_total F) hp hS hb.
have hI := measure_integral_graph_equivalent (power_norm_graph F) hPower.
have hJ := hInt (Q F) (real_power b p) hI.
have hPow := measure_integral_graph_equivalent (fun x z => iff_sym (power_norm_graph (fun t => F (tau t)) x z)) hJ.
have hb0 := @measure_lp_norm_nonnegative R T V N hN (mu S) p (partial_function_total F)
  (hm S) hp hS.
rewrite hb lee_fin in hb0.
rewrite (@measure_lp_norm_of_integral R T V N hN (mu W) p (partial_function_total (fun x => F (tau x)))
  _ (hm W) hp hW hPow) /extended_positive_power.
by rewrite real_power_product ?real_power_nonnegative // real_power_root_cancel // (lt_le_trans ltr01 hp).
Qed.

Theorem menne_3_2_ball_affine_lp_to_unit (F : T -> E) b :
  M U F -> L U F=b%:E ->
  L B (fun x => F (f x)) = (real_power c^-1 p^-1*b)%:E.
Proof.
move=> hF hb.
have hc : 0 <= c^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
refine (@affine_scaled_lp U B f c^-1 F b hc hF _ hb _).
- exact: (@menne_3_2_ball_affine_measurable_to_unit R m a r hr E F hF).
exact: (@menne_3_2_ball_affine_integral_to_unit R m a r hr).
Qed.

Theorem menne_3_2_ball_affine_lp_to_original (F : T -> E) b :
  M B F -> L B F=b%:E ->
  L U (fun x => F (g x)) = (real_power c p^-1*b)%:E.
Proof.
move=> hF hb.
refine (@affine_scaled_lp B U g c F b (exprn_ge0 _ (ltW hr)) hF _ hb _).
- exact: (@menne_3_2_ball_affine_measurable_to_original R m a r hr E F hF).
exact: (@menne_3_2_ball_affine_integral_to_original R m a r hr).
Qed.
End BallAffineGradientNorm.
