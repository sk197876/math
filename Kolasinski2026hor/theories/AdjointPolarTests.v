(** MK2, Lemma 6.11, p. 19. Realise scalar nonnegative
    dual tests by bounded vector tests in the direction of u. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EllipticSymbolOperator InnerNorm InnerNormInequalities
  InnerProductUP Bilinear HilbertFormCompactness RealNormUP NormMetric FiniteCoordinates CoordinateProjection
  SphereIntegralParametric RealMetricBackground RealReciprocalBorel MeasurableTotalBasic
  PartialFunctionBasic MeasurableFunctionUP MeasureUP TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  TotalScalarMeasurability TotalScalarArithmetic.
From GT2001 Require Import SobolevGradientLength.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointPolarTests.
Variables (R : realType) (E : choiceType) (k : nat).
Local Notation Y := (R_n R k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation RT := (real_line_metric R).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Local Notation L t := (total_scalar_lp mu t%:E).
Local Notation N t := (finite_total_scalar_lp_norm mu t%:E).
Local Notation Meas f := (is_measure_measurable_function mu (total_scalar_function f)).

Theorem mk2_6_11_bounded_polar_test (u : E -> Y) (f : E -> R) :
  1 <= p -> (forall j, L 1 (fun x => u x j)) -> L p f -> (forall x, 0 <= f x) ->
  exists theta : E -> Y,
    (forall j, L p (fun x => theta x j)) /\ N p (fun x => NY (theta x)) <= N p f /\
    (forall x, NY (theta x) <= f x) /\ forall x, dot (theta x) (u x) = f x * NY (u x).
Proof.
move=> hp hu hf hf0.
pose rho x := NY (u x).
pose theta x := (f x*(rho x)^-1)*:u x.
have hR := @gt_sobolev_gradient_length_lp R E k mu hm 1 (lexx _) u hu.
have hrho x : 0 <= rho x := inner_norm_nonnegative hY _.
have hRecip : Meas (fun x => (rho x)^-1).
  apply: (@real_total_scalar_measurable R E mu hm).
  exact: (@measurable_total_borel_postcomposition R E RT RT mu hm rho (fun s => s^-1)
    (@total_scalar_real_measurable R E mu hm rho hR.2.1) (@real_reciprocal_borel R)).
have hFactor : Meas (fun x => f x*(rho x)^-1) := @measurable_total_scalar_product R E mu hm _ _ hf.2.1 hRecip.
have hTheta0 : forall x, NY (theta x) <= f x.
  move=> x.
  rewrite /theta inner_normZ normrM (ger0_norm (hf0 x)) normfV.
  fold (rho x); rewrite (ger0_norm (hrho x)).
  case: (eqVneq (rho x) 0)=> [h|h].
  - by rewrite h mulr0; exact: hf0 x.
  have hInv : (rho x)^-1 * rho x = 1 := mulVf h.
  by rewrite -mulrA hInv mulr1.
have hCoord (v : Y) j : `|v j| <= NY v.
  have h := @inner_cauchy R Y dot hY v (@coordinate_basis R k j).
  by rewrite euclidean_inner_basis coordinate_basis_inner_norm mulr1 in h.
have hT j : L p (fun x => theta x j).
  have e0 : (fun x => theta x j) = fun x => (f x*(rho x)^-1)*u x j.
    by apply: funext=> y; rewrite /theta ffunE scalar_scaleE.
  have hm0 : Meas (fun x => theta x j).
    rewrite e0; exact: (@measurable_total_scalar_product R E mu hm _ _ hFactor (hu j).2.1).
  apply: (@total_scalar_lp_domination R E mu hm p%:E f (fun x => theta x j) hf hm0)=> x.
  rewrite (ger0_norm (hf0 x)).
  exact: le_trans (hCoord (theta x) j) (hTheta0 x).
have hL := @gt_sobolev_gradient_length_lp R E k mu hm p hp theta hT.
exists theta; split=> //; split.
- apply: (@finite_total_scalar_lp_norm_order R E mu hm p%:E _ _ hL hf)=> x.
  by rewrite (ger0_norm (hf0 x)) (ger0_norm (inner_norm_nonnegative hY _)); exact: hTheta0 x.
split=> // x.
have eSq : dot (u x) (u x)=rho x*rho x by rewrite /rho -expr2 inner_norm_sqr.
rewrite /theta (bilZl (inner_bilinear hY)) eSq.
change ((f x*(rho x)^-1)*(rho x*rho x) = f x*rho x).
case: (eqVneq (rho x) 0)=> [h|h].
- by rewrite h !mulr0.
have hInv : (rho x)^-1 * rho x = 1 := mulVf h.
by rewrite -!mulrA [(rho x)^-1*(rho x*rho x)]mulrA hInv mul1r.
Qed.
End AdjointPolarTests.
