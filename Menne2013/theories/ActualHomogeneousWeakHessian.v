(** Menne (2013), Lemma 3.6, p. 725. Use the actual nonlinear
    homogeneous equation to obtain the weak Hessian estimate
    in terms of the first gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom SphereIntegralParametric InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  FiniteCoordinates NormDifferentialUP CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EuclideanGramDifferentialAlgebra
  RealMetricBackground BorelFunctionUP MeasureUP MeasureRestriction MeasureIntegralUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower RealPowerContinuity
  MeasureIntegralGraphEquivalence RadialHolderExtensionPolar SummableRealFunctionUP.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative PotentialMorreyMollification.
From Federer Require Import MetricProductBackground NormMetric ContinuousMultilinearUP
  ContinuousMultilinearSealed ContinuousMultilinearOne NormHigherDifferentialUP.
From Menne2013 Require Import BorelShiftedHomogeneousCoefficients HomogeneousWeakHessianGradientBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ActualHomogeneousWeakHessian.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation E := (real_norm_metric_space GH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o NH NS GH GS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o NH NS GH GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o NH NS GH GS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o NH NS GH GS).
Local Notation first D z := (continuous_multilinear_one_operator (hZ 1%N) (D 1%N z)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f c := (is_measure_integral (mu W) (real_total_integrand f) c%:E).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation L2 W := (L W (2:R)).
Local Notation N W p := (finite_total_scalar_lp_norm (mu W) p%:E).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun t : R^o => `|t|) 2).
Local Notation d W phi := (@current_map_differential R m k W phi).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation Dq z h F := (fun x : X => h^-1*:(F (z+x)-F x)).
Local Notation Len F := (fun x : X => NH (F x)).
Variable p : R.
Hypotheses (hp : 2 <= p) (hmp : m%:R < p).

Theorem menne_3_6_actual_homogeneous_hessian_gradient_bound :
  exists (A0 : A) (eps Gamma : R),
    (forall v w, elliptic_form_value A0 v w=dot v w) /\ 0 < eps /\ 0 < Gamma /\
  forall (G : H -> R^o) (D : forall j, H -> Z j) (Hess : H -> A) L0 M0,
    (forall j x, has_norm_higher_differential NH ev ZN setT G j x (D j x)) ->
    (forall z t, Hess z t=ev 2%N [ffun j => tnth t j] (D 2%N z)) ->
    0 <= L0 -> 0 <= M0 ->
    (forall z, ZN 2%N (D 2%N z) <= M0) ->
    (forall z, (op (Hess z) <= M0%:E)%E) ->
    (forall z, (op (Hess z-A0)%R <= eps%:E)%E) ->
    (forall z y, (op (Hess z-Hess y)%R <= (L0*NH (z-y))%:E)%E) ->
  forall (a : T) r (v : X -> Y) (F : T -> E) b,
    0 < r -> is_borel_function F ->
    (forall j, L2 (B a r) (fun x => v x j)) ->
    (forall i j, L2 (B a r) (fun x => F x (ex i) j) /\
      has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i) (fun x => v x j) (fun x => F x (ex i) j)) ->
    I (B a r) (Len F) b ->
    (forall phi, is_elliptic_system_test (B a r) phi ->
      I (B a r) (fun x => first D (F x) (d (B a r) phi x)) 0) ->
    forall e i j, exists w : X -> R,
      L (B a (r/2)) p w /\ N (B a (r/2)) p w <= Gamma*real_power r (-m%:R-1+m%:R/p)*b /\
      has_weak_derivative (hB a (r/2)) (gt_one_coordinate_multiindex e) (fun x => F x (ex i) j) w.
Proof.
have [A0 [eps [Gamma [hRef [he [hGamma hEst]]]]]] :=
  @menne_3_6_homogeneous_hessian_gradient_bound R n k p hp hmp.
exists A0,eps,Gamma; split; first exact hRef.
split; first exact he.
split; first exact hGamma.
move=> G D Hess L0 M0 hD hEval hL hM hD2 hH2 hClose hLip a r v F b hr hBF hv hWeak hb hSta.
have [C [hBorel [hNear hEq]]] := @menne_3_6_borel_shifted_homogeneous_coefficients R m k G D hD
  A0 Hess hRef hEval L0 M0 eps hL hM hD2 hH2 hClose hLip a r F hBF hSta.
exact: (hEst a r v F C b hr hNear hBorel hv hWeak hb hEq).
Qed.
End ActualHomogeneousWeakHessian.
