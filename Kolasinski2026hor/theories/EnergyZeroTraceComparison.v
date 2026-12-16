(** MK2, Lemma 6.16, pp. 21–22. Use the zero-trace approximation in the energy estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormDifferentialUP CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureRestriction Distributions
  MeasureUP MeasureAlmostUP MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From MK2 Require Import EllipticOperators NegativeNorms
  VectorSobolevTrace EnergyWeakIdentity EnergyWeakComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EnergyZeroTraceComparison.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation value := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation p := ((2:R)%:E).
Local Notation length F := (fun x : T => NH (F x)).
Local Notation L2 F := (total_scalar_lp mu p (length F)).
Local Notation l2 F := (finite_total_scalar_lp_norm mu p (length F)).

Variable A : X -> S_m H R^o 2.
Local Notation energy F G := (real_total_integrand
  (fun x : T => elliptic_form_value (A x) (F x) (G x))).
Local Notation integrable F G := (is_measure_measurable_function mu (energy F G)).
Local Notation integral F G a := (is_measure_integral mu (energy F G) (a%:E)).

(** The zero-trace conclusion of 6.16 from the represented
    weak gradients and the averaged Hessian in its proof. *)
Theorem mk2_6_16_zero_trace_comparison (u v : X -> Y)
    (dF : H -> Hom H R^o) (Du Dv Dw : X -> H)
    (S : DD) (c M b : R) :
  measure_measurable Leb (U : set T) -> 0 < c -> 0 <= M -> 0 <= b ->
  (forall x, (@symmetric_operator_norm R H R^o NH GH.1
    (fun z : R^o => (`|z|)%R) 2 (A x) <= M%:E)%E) ->
  measure_almost_everywhere mu
    [set x | c * (NH (Dv x-Du x))^+2 <=
      elliptic_form_value (A x) (Dv x-Du x) (Dv x-Du x)] ->
  @mk2_6_16_vector_w1p_zero_trace R m k U hU 2
    (fun x => v x-u x) (fun x => Dv x-Du x) ->
  L2 (fun x => Du x-Dw x) ->
  integrable (fun x => Dv x-Du x) (fun x => Dv x-Du x) ->
  (forall theta, integrable (grad theta) (fun x => Dv x-Du x)) ->
  (forall theta, integrable (grad theta) (fun x => Du x-Dw x)) ->
  @mk2_6_2_L_action R m k U hU U dF Dv S ->
  @mk2_6_2_L_action R m k U hU U dF Dw 0 ->
  measure_almost_everywhere mu
    [set x | forall t, dF (Dv x) t - dF (Dw x) t =
      elliptic_form_value (A x) t (Dv x-Dw x)] ->
  (@mk2_6_6_negative_norm R m k U hU 0 p S <= b%:E)%E ->
  l2 (fun x => Dv x-Du x) <= c^-1 * (M * l2 (fun x => Du x-Dw x) + b).
Proof.
move=> hMu hc hM hb hA hLower hTrace hE hMeas hMeasD hMeasE hv hw hSegment hNeg.
pose D := fun x => Dv x-Du x.
pose E := fun x => Du x-Dw x.
have [theta [hTheta [hDiff hApprox]]] :=
  @mk2_6_16_zero_trace_test_sequence R m k U hU 2 (fun x => v x-u x) D hTrace.
have hD : L2 D.
  exact: hTrace.1.2.2.2.1.
apply: (@mk2_6_16_comparison_by_approximation R m k U hU A D E S theta c M b
  hc hM hb hA hLower hD hE hTheta hDiff hMeas
  (fun n => hMeasD (theta n)) (fun n => hMeasE (theta n)) _ hNeg hApprox).
move=> n a e ha he.
exact: (@mk2_6_16_weak_identity R m k U hU dF A Du Dv Dw S (theta n)
  a e hMu hv hw hSegment ha he).
Qed.
End EnergyZeroTraceComparison.
