(** Federer (1969), 5.2.6, p. 541. After applying
    the square estimate to the regularized tests,
    Fubini removes the smoothing kernel of mass one. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureIntegralComparison MeasureNonnegativeIntegral MeasureAlmostUP MeasureAlmostBasic
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition PartialExtendedOrderLoci
  ProductFunctionFubini ProductMeasure PartialProductSections ParameterizedIntegral ParameterizedIntegralLaws
  CountablyMeasurableFunctions CountablyMeasurableUP
  SummableRealFunctionUP SummableRealArithmetic EllipticSmoothingSquare.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_smoothing_square_average]:
    Federer 5.2.6, p. 541, the Fubini calculation after
    the square of each test is averaged against Phi_e.
    A weight with unit mass in the transverse section
    gives exactly the original square integral. *)
Theorem elliptic_smoothing_square_average (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (kernel : X -> X -> R) (w : X -> R) (a : \bar R) :
  (forall x y, 0 <= kernel x y) ->
  (forall y, is_measure_integral mu (real_total_integrand (fun x => kernel x y)) (1:R)%:E) ->
  is_measure_integral mu (real_total_integrand (fun y => (w y)^+2)) a ->
  is_countably_measure_measurable_function (product_measure hm hm)
    (0 : extended_real_line R)
    (real_total_integrand (fun p : X * X => kernel p.1 p.2*(w p.2)^+2)) ->
  is_measure_integral mu
    (parameterized_integral mu (fun x => real_total_integrand (fun y => kernel x y*(w y)^+2))) a.
Proof.
move=> hNonneg hMass hSquare hMeas.
pose F := real_total_integrand (fun p : X * X => kernel p.1 p.2*(w p.2)^+2).
have hProd := product_measure_is_measure hm hm.
have hPositive : measure_almost_everywhere (product_measure hm hm)
    (partial_extended_nonnegative_locus F).
  apply: (@measure_almost_everywhere_mono R [the choiceType of (X * X)%type]
    _ hProd setT _ _ (measure_almost_everywhere_true hProd)).
  move=> [x y] _; exists (kernel x y*(w y)^+2)%:E; split.
  - exact/real_total_integrand_graph.
  - by rewrite lee_fin; exact: mulr_ge0 (hNonneg x y) (sqr_ge0 _).
have [I hI] := nonnegative_measurable_function_integrable hProd
  (countably_measurable_function_measurable hMeas) hPositive.
have [hVert hHoriz] := @product_function_fubini R X X mu mu hm hm F I hI hMeas.
have hTotal : is_measure_integral mu (partial_function_total (fun y => ((w y)^+2)%:E)) a.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hSquare)=> y z.
  exact: real_total_integrand_graph.
have hOpposite : is_measure_integral mu
    (parameterized_integral mu (partial_product_horizontal_section F)) a.
  apply: (@parameterized_integral_total_outer_transfer R X X mu mu hm _
    (fun y => ((w y)^+2)%:E) _ _ hTotal).
  apply: (@measure_almost_everywhere_mono R X mu hm setT _ _
    (measure_almost_everywhere_true hm))=> y _.
  have hScale := @real_total_integral_scale R X mu hm (fun x => kernel x y) 1
    ((w y)^+2) (hMass y).
  rewrite mulr1 in hScale.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hScale)=> x z.
  change (partial_function_graph (real_total_integrand (fun t => (w y)^+2*kernel t y)) x z <->
    partial_function_graph F (x,y) z).
  by rewrite /F !real_total_integrand_graph /= mulrC.
have he := measure_integral_unique hHoriz hOpposite.
rewrite he in hVert.
apply: (@measure_integral_graph_equivalent R X mu _ _ a _ hVert).
apply: parameterized_integral_graph_equivalent=> x y z.
change (partial_function_graph F (x,y) z <->
  partial_function_graph (real_total_integrand (fun t => kernel x t*(w t)^+2)) y z).
by rewrite /F !real_total_integrand_graph.
Qed.

(** Source for [elliptic_smoothing_square_contraction]:
    the square-integral contraction in Federer 5.2.6,
    p. 541. The actual integral values of the smoothed
    test and of the original test appear on both sides. *)
Theorem elliptic_smoothing_square_contraction (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (kernel : X -> X -> R) (w v : X -> R) (a b : \bar R) :
  (forall x y, 0 <= kernel x y) ->
  (forall x, is_measure_integral mu (real_total_integrand (kernel x)) (1:R)%:E) ->
  (forall y, is_measure_integral mu (real_total_integrand (fun x => kernel x y)) (1:R)%:E) ->
  (forall x, is_measure_integral mu (real_total_integrand (fun y => kernel x y*w y)) (v x)%:E) ->
  (forall x, exists q : R, is_measure_integral mu
    (real_total_integrand (fun y => kernel x y*(w y)^+2)) q%:E) ->
  is_measure_integral mu (real_total_integrand (fun y => (w y)^+2)) a ->
  is_measure_integral mu (real_total_integrand (fun x => (v x)^+2)) b ->
  is_countably_measure_measurable_function (product_measure hm hm)
    (0 : extended_real_line R)
    (real_total_integrand (fun p : X * X => kernel p.1 p.2*(w p.2)^+2)) ->
  (b <= a)%E.
Proof.
move=> hK hRow hCol hMean hFibre hBefore hAfter hMeas.
have hAverage := @elliptic_smoothing_square_average R X mu hm
  kernel w a hK hCol hBefore hMeas.
apply: (@measure_integral_monotone R X mu hm _ _ b a hAfter hAverage).
apply: (@measure_almost_everywhere_mono R X mu hm setT _ _
  (measure_almost_everywhere_true hm))=> x _.
have [q hQ] := hFibre x.
exists ((v x)^+2)%:E,q%:E; split.
- exact/real_total_integrand_graph.
- split.
  + by apply/parameterized_integral_specification.
  + rewrite lee_fin.
    exact: (@elliptic_smoothing_square_weighted_mean R X mu hm w (kernel x)
      (v x) q (hK x) (hRow x) (hMean x) hQ).
Qed.
