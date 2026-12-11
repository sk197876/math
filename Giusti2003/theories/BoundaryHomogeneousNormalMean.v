(** Giusti (2003), section 10.2, equations (10.26)–(10.27).
    Averaging the homogeneous equation preserves its zero load.
    Applying the equation to the deviation from the mean recovers
    the normal-normal oscillation from the other second derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm HilbertFormCompactness RealNormUP NormMetric Hom SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EllipticSymbolOperator EllipticConvolutionTools EllipticSymbolProfile
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasureIntegralUP
  SummableRealFunctionUP PartialFunctionBasic MeasurableFunctionUP
  MeasureVectorIntegralUP MeasureVectorIntegralZero MeasureVectorIntegralAlmostEquality.
From Giusti2003 Require Import BoundaryNormalBlock BoundaryNormalSquareIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHomogeneousNormalMean.
Variables (R : realType) (S : choiceType) (n k : nat).
Local Notation m := (n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom (R_n R m) Y).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NY := (inner_norm hY).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation YT := (real_norm_metric_space GY).
Local Notation GH := (inner_norm_real_norm hH).
Variable mu : set S -> \bar R.
Hypothesis hm : is_measure mu.
Variable A : S_m H R^o 2.
Local Notation core := (elliptic_symbol_core A).
Variable V : 'I_m -> 'I_m -> S -> Y.
Variable total : 'I_m -> 'I_m -> Y.
Variable mass : R.
Local Notation F f := (partial_function_total (f : S -> YT)).
Local Notation IV f y := (is_measure_vector_integral mu (F f) y).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Definition dev (x : S) (i j : 'I_m) := V i j x - mass^-1 *: total i j.
Local Notation rhs x := (- giusti_10_3_tangential_contribution A (dev x)).

Lemma giusti_10_7_homogeneous_hessian_mean :
  (forall i j, IV (V i j) (total i j)) ->
  measure_almost_everywhere mu [set x | core (fun i j => V i j x) = 0] ->
  core (fun i j => mass^-1 *: total i j) = 0.
Proof.
move=> hV hEq.
have hSum := @elliptic_symbol_core_integral R m k A S mu hm V total hV.
have hAE : measure_almost_equal mu (F (fun x => core (fun i j => V i j x))) (F (fun _ => 0)).
  by rewrite /measure_almost_equal partial_function_total_agreement.
have hi := @measure_vector_integral_almost_equal R S Y NY GY mu hm _ _ _ hSum hAE.
have h0 := @measure_vector_integral_zero R S Y NY GY mu hm.
rewrite elliptic_symbol_core_scale (@measure_vector_integral_unique R S Y NY GY mu _ _ _ hi h0).
exact: scaler0.
Qed.

Theorem giusti_10_7_homogeneous_normal_square_oscillation (c M b : R) :
  (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M%:E)%E ->
  is_strong_ellipticity_bound A c ->
  (forall i j, IV (V i j) (total i j)) ->
  measure_almost_everywhere mu [set x | core (fun i j => V i j x) = 0] ->
  is_measure_measurable_function mu (F (fun x => dev x ord0 ord0)) ->
  I (fun x => (NY (rhs x))^+2) b ->
  exists a, I (fun x => (NY (dev x ord0 ord0))^+2) a /\ 0 <= a <= (c^-1)^+2*b.
Proof.
move=> hA hc hV hEq hNorm hB.
have hMean := giusti_10_7_homogeneous_hessian_mean hV hEq.
have hDev : measure_almost_everywhere mu [set x | core (dev x) = 0].
  apply: (@measure_almost_everywhere_mono R S mu hm _ _ _ hEq)=> x hx.
  have e : dev x = fun i j => (-1) *: (mass^-1 *: total i j)+V i j x.
    by apply: funext=> i; apply: funext=> j; rewrite /dev scaleN1r addrC.
  change (core (dev x) = 0).
  by rewrite e elliptic_symbol_core_linear hMean hx scaler0 add0r.
have hEq0 : measure_almost_everywhere mu [set x |
    (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M%:E)%E /\
      is_strong_ellipticity_bound A c /\ core (dev x)=0].
  by apply: (@measure_almost_everywhere_mono R S mu hm _ _ _ hDev)=> x hx; split=> //; split.
have h := @giusti_10_3_normal_square_integral R S n k mu hm (fun _ => A)
  (fun x i j => dev x i j) (fun _ => 0) c M b hEq0 hNorm.
apply: h.
have e : (fun x => (NY (0-giusti_10_3_tangential_contribution A (dev x)))^+2) =
    fun x => (NY (rhs x))^+2 by apply: funext=> x; rewrite sub0r.
by rewrite e.
Qed.
End BoundaryHomogeneousNormalMean.
