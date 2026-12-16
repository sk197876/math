(** MK2, proof of Lemma 8.2(r). Apply Hölder at exponents two
    and two to the nonnegative tilt and the constant one
    with respect to the restricted weight measure. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralComparison MeasureAlmostUP PartialExtendedOrderLoci
  MeasureCharacteristicIntegral CharacteristicFunctionUP SummableRealFunctionUP
  PartialFunctionUP PartialNormPower PartialScalarProduct TotalScalarLpUP
  MeasureLpNorm MeasureHolderEquality MeasurableNormedBasic RealNormUP NormMetric
  ExtendedPositivePower RealPower RealPowerHalfNatural RealPowerNaturalHausdorff
  SummableRealArithmetic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SquaredTiltHolder.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis hm : is_measure mu.
Local Notation abs := (fun x : R => `|x|).
Local Notation integral f a :=
  (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation measurable f :=
  (@is_measure_measurable_function R X
    [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)]
    mu (total_scalar_function f)).

Local Lemma scalar_l2_norm_sqrt (f : X -> R) b :
  measurable f -> (forall x, 0 <= f x) -> 0 <= b ->
  integral (fun x => (f x)^+2) b ->
  measure_lp_norm mu abs 2 (total_scalar_function f) = (Num.sqrt b)%:E.
Proof.
move=> meas_f f0 b0 integral_square.
have power_integral : is_measure_integral mu
    (partial_norm_power abs 2 (total_scalar_function f)) b%:E.
  apply: (measure_integral_graph_equivalent _ integral_square)=> x z.
  rewrite real_total_integrand_graph; split.
  - move=> hz; exists (f x); split=> //.
    by rewrite (ger0_norm (f0 x)) (@real_power_natural_exponent R _ 2 (f0 x)).
  - move=> [y [eq_f val]].
    have eq_fx : f x = y := eq_f.
    by move: val; rewrite -eq_fx (ger0_norm (f0 x))
      (@real_power_natural_exponent R _ 2 (f0 x)).
rewrite (@measure_lp_norm_of_integral R X R^o abs (scalar_absolute_value_norm R)
  mu 2 (total_scalar_function f) _ hm (ler1n R 2) meas_f power_integral).
rewrite /extended_positive_power -div1r; congr (_%:E).
have [->|b_ne] := eqVneq b 0.
  have positive_half : (0 < 1/2 :> R) by rewrite divr_gt0 ?ltr01 ?ltr0n.
  by rewrite (real_power_zero_base (lt0r_neq0 positive_half)) ?sqrtr0.
have bp : 0 < b by rewrite lt_neqAle eq_sym b_ne b0.
exact: real_power_positive_square_root.
Qed.

(** Integrals and total mass are real numbers for this use of
    the Cauchy–Schwarz inequality in the proof of MK2 8.2(r). *)
Theorem mk2_square_integral_le_mass_mul_square_integral (f : X -> R) (a b M : R) :
  mu setT = M%:E -> measurable f -> (forall x, 0 <= f x) ->
  0 <= b -> integral f a -> integral (fun x => (f x)^+2) b ->
  a^+2 <= M*b.
Proof.
move=> mass meas_f f0 b0 integral_f integral_square.
pose one := fun _ : X => (1 : R).
have mass0 : 0 <= M by have := measure_nonnegative hm setT; rewrite mass lee_fin.
have characteristic : is_characteristic_function (@setT X) one.
  by constructor=> [x _ //| x impossible]; exfalso; exact: impossible I.
have integral_one := @measure_characteristic_integral R X mu hm setT one
  characteristic (measure_measurable_whole hm).
rewrite mass in integral_one.
have measure_one : measurable one.
  exact: (@measurable_normed_total_constant R X R^o abs (scalar_absolute_value_norm R)
    mu hm 1).1.
have integral_one_square : integral (fun x => (one x)^+2) M.
  have square_one : (fun x => (one x)^+2) = one.
    by apply: funext=> x; rewrite /one expr1n.
  by rewrite square_one.
have product_integral : is_measure_integral mu
    (partial_scalar_product (total_scalar_function f) (total_scalar_function one)) a%:E.
  apply: (measure_integral_graph_equivalent _ integral_f)=> x z.
  rewrite real_total_integrand_graph partial_scalar_product_graph; split.
  - move=> hz; exists (f x), (one x); split=> //; split=> //.
    by rewrite /one mulr1.
  - move=> [y [w [fy [ow value]]]].
    have f_y : f x = y := fy.
    have one_w : 1 = w := ow.
    by move: value; rewrite -f_y -one_w mulr1.
have conjugate : ((2 : R)^-1 + (2 : R)^-1 = 1).
  by field.
have C := @measure_holder_integral_bound R X mu hm 2 2 (Num.sqrt b) (Num.sqrt M) a
  _ _ (ler1n R 2) (ler1n R 2) conjugate meas_f measure_one
  (scalar_l2_norm_sqrt meas_f f0 b0 integral_square)
  (scalar_l2_norm_sqrt measure_one (fun _ => ler01) mass0 integral_one_square)
  product_integral.
have rhs0 := mulr_ge0 (sqrtr_ge0 b) (sqrtr_ge0 M).
have squared : `|a|^+2 <= (Num.sqrt b * Num.sqrt M)^+2.
  by rewrite (ler_sqr (normr_ge0 a) rhs0).
by move: squared; rewrite -normrX (ger0_norm (sqr_ge0 a)) exprMn !sqr_sqrtr // mulrC.
Qed.

(** Integrate the pointwise squared norm comparison before
    multiplying it by the mass of the restricted varifold. *)
Theorem mk2_integrated_squared_tilt_comparison (f g : X -> R) (a b M c d : R) :
  mu setT = M%:E -> measurable f -> (forall x, 0 <= f x) -> 0 <= b ->
  integral f a -> integral (fun x => (f x)^+2) b -> integral g d ->
  (forall x, (f x)^+2 <= c * g x) ->
  a^+2 <= c * M * d.
Proof.
move=> mass meas_f f0 b0 integral_f integral_square integral_g comparison.
have mass0 : 0 <= M by have := measure_nonnegative hm setT; rewrite mass lee_fin.
have scaled := @real_total_integral_scale R X mu hm g d c integral_g.
have pointwise : measure_almost_everywhere mu
    (partial_extended_le_locus (real_total_integrand (fun x => (f x)^+2))
      (real_total_integrand (fun x => c * g x))).
  have full : partial_extended_le_locus (real_total_integrand (fun x => (f x)^+2))
      (real_total_integrand (fun x => c * g x)) = setT.
    apply/seteqP; split=> // x _.
    exists ((f x)^+2)%:E, (c*g x)%:E.
    by rewrite !real_total_integrand_graph lee_fin comparison.
  by rewrite full /measure_almost_everywhere setCT (measure_empty hm).
have bound_square := measure_integral_monotone hm integral_square scaled pointwise.
have bound_real : b <= c*d by move: bound_square; rewrite lee_fin.
have holder := mk2_square_integral_le_mass_mul_square_integral mass meas_f f0 b0
  integral_f integral_square.
have reordered : M*(c*d) = c*M*d by ring.
have scaled_bound := ler_wpM2l mass0 bound_real.
rewrite reordered in scaled_bound.
exact (le_trans holder scaled_bound).
Qed.

End SquaredTiltHolder.
