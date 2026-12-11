(** Federer (1969), 5.2.8(1), (3), (5), p. 544: the radial integrals
    of r^(s-1) over a positive segment, for every real s. They give
    (r^s-e^s)/s when s is not zero and log r - log e when s is zero. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets constructive_ereal
  topology num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import RealMetricBackground RealNormUP RealPower RealPowerSuccessor RealPowerDifferential
  RealExponentialSealed RealLogarithmDifferential ScalarDifferentialContinuity ScalarPositiveClassZero Hom
  NormDifferentialArithmetic NormHigherCurveDerivativeUP
  NormDifferentialUP NormDifferentialLocal NormClassOneUP NormedCurveFundamentalTheorem
  NormedStieltjesUP NormedStieltjesLocal NormedStieltjesUnique NormedStieltjesLaws
  StieltjesSubstitution SegmentRetractionTopology StieltjesIntegral StieltjesMonotone CurveVariationUP CurveArcLength
  LebesgueContinuousDegenerateIntegral LebesgueScalarMeasure MeasureSubsetIntegral MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialZeroExtension SummableRealFunctionUP ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AnnulusPolarSegment.
Variable R : realType.

(** Source for [positive_segment_primitive_integral]: Federer 5.2.8,
    p. 544, the evaluation of the radial integral from eps to rho
    through a primitive. The finite fundamental theorem of 3.1.11 is
    applied on the positive half line, where r^(p-1) is continuous. *)
Local Lemma positive_segment_primitive_integral (p a b : R) (F : R -> R) :
  0 < a -> a <= b ->
  (forall x : R, 0 < x -> has_norm_differential (fun s : R^o => `|s|) (fun s : R^o => `|s|) setT
     (F : R^o -> R^o) x (@NormHigherCurveDerivativeUP.scalar_coefficient_linear_map R R^o
       (real_power x (p-1)))) ->
  is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
    (real_total_integrand (fun x : R => real_power x (p-1))) (F b - F a)%:E.
Proof.
move=> ha hab hF.
pose D := fun x : R => real_power x (p-1).
pose A := fun x : R^o => 0 < x.
have hAt x (hx : 0 < x) :
    (fun t : real_line_metric R => (D t : real_line_metric R)) @ (x : real_line_metric R) -->
      (D x : real_line_metric R).
  exact: scalar_differential_continuous_at (real_power_differential (p-1) hx).
have hC : norm_class_zero (fun s : R^o => `|s|) (fun s : R^o => `|s|) A D.
  exact: scalar_positive_continuity_class_zero hAt.
have hAB x : a <= x <= b -> A x.
  move=> /andP [hax _]; exact: lt_le_trans ha hax.
have hD x : A x -> has_norm_differential (fun s : R^o => `|s|) (fun s : R^o => `|s|) A F x
    (@NormHigherCurveDerivativeUP.scalar_coefficient_linear_map R R^o (D x)).
  move=> hx; exact: (norm_differential_restrict (fun y (_ : A y) => Logic.I) (hC x hx).1 (hF x hx)).
have hFTC := @normed_curve_fundamental_theorem R R^o (fun s : R^o => `|s|)
  (@scalar_absolute_value_norm R) A F D a b hab hAB hD hC.
pose q (x : R) : R := D (segment_retraction a b x).
have hq : continuous (q : real_line_metric R -> real_line_metric R).
  move=> x U hU.
  have /andP [hLower _] := segment_retraction_bounds x hab.
  have hPos : 0 < segment_retraction a b x := lt_le_trans ha hLower.
  have hLocal := hAt (segment_retraction a b x) hPos.
  exact ((@segment_retraction_continuous R a b x) _ (hLocal U hU)).
have hEq x : a <= x <= b -> D x = q x.
  by move=> hx; rewrite /q segment_retraction_id.
have hFTCq := normed_stieltjes_integral_segment_agreement hEq hFTC.
have hId : curve_locally_finite_variation ((fun x : R => x) : R -> real_line_metric R).
  apply: monotone_locally_finite_variation; by move=> x y hxy.
have hRS := normed_stieltjes_scalar_agreement hId hq hab.
have hValue := normed_stieltjes_integral_unique (@scalar_absolute_value_norm R) hFTCq hRS.
have hLeb := lebesgue_continuous_segment_integral_including_diagonal hq hab.
rewrite -hValue in hLeb.
apply: measure_integral_graph_equivalent _ hLeb=> x z.
rewrite !partial_function_zero_extension_graph !real_total_integrand_graph.
have hOn : (`[a,b] : set (real_line_metric R)) x -> q x = real_power x (p-1).
  rewrite /= in_itv /= => hx; symmetry; exact: hEq x hx.
split.
- move=> [[hx hz]|[hx hz]].
  + left; split=> //; by rewrite -(hOn hx).
  + right; by split.
- move=> [[hx hz]|[hx hz]].
  + left; split=> //; by rewrite (hOn hx).
  + right; by split.
Qed.

(** Source for [real_power_segment_integral]: Federer 5.2.8, p. 544,
    the radial integral of r^(s-1) from eps to rho in the estimates of
    (1), (3) and (5). Every nonzero real exponent is allowed. *)
Theorem real_power_segment_integral (p a b : R) :
  p != 0 -> 0 < a -> a <= b ->
  is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
    (real_total_integrand (fun x : R => real_power x (p-1)))
    (p^-1 * (real_power b p - real_power a p))%:E.
Proof.
move=> hp ha hab.
have h := @positive_segment_primitive_integral p a b (fun x => p^-1 * real_power x p) ha hab.
rewrite -mulrBr in h; apply: h=> x hx.
have hScale := @norm_differential_scale R R^o R^o (fun s : R^o => `|s|) (fun s : R^o => `|s|)
  (@scalar_absolute_value_norm R) (@scalar_absolute_value_norm R) setT
  (fun x : R^o => real_power x p) x (real_power_linear_term p x) p^-1 (real_power_differential p hx).
have hMap : p^-1 *: real_power_linear_term p x =
    @NormHigherCurveDerivativeUP.scalar_coefficient_linear_map R R^o (real_power x (p-1)).
  apply: hom_ext=> v.
  change (p^-1 * ((p * real_power x (p-1)) * v) = v * real_power x (p-1)).
  by rewrite !mulrA mulVf // mul1r mulrC.
by rewrite hMap in hScale.
Qed.

(** Source for [real_power_minus_one]: Federer 5.2.8, p. 544, the
    integrand r^(-1) of the logarithmic case m+lambda+delta = 0. *)
Lemma real_power_minus_one (x : R) : 0 < x -> real_power x (-1) = x^-1.
Proof.
move=> hx.
have h := @real_power_add_exponents_positive R x 1 (-1) hx.
rewrite subrr real_power_zero_exponent real_power_one_exponent ?(ltW hx) // in h.
apply: (mulfI (lt0r_neq0 hx)); by rewrite -h mulfV ?lt0r_neq0.
Qed.

(** Source for [logarithm_segment_integral]: Federer 5.2.8, p. 544,
    the radial integral of r^(-1) from eps to rho, which occurs when
    the exponent s = m+lambda+delta of the annular estimate is zero. *)
Theorem logarithm_segment_integral (a b : R) :
  0 < a -> a <= b ->
  is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
    (real_total_integrand (fun x : R => real_power x (-1)))
    (RealExponential.logarithm b - RealExponential.logarithm a)%:E.
Proof.
move=> ha hab.
have h := @positive_segment_primitive_integral 0 a b (@RealExponential.logarithm R) ha hab.
rewrite sub0r in h; apply: h=> x hx.
have hLog := real_logarithm_differential hx.
have hMap : real_logarithm_linear_term x =
    @NormHigherCurveDerivativeUP.scalar_coefficient_linear_map R R^o (real_power x (-1)).
  apply: hom_ext=> v.
  change (x^-1 * v = v * real_power x (-1)).
  by rewrite real_power_minus_one // mulrC.
by rewrite hMap in hLog.
Qed.
End AnnulusPolarSegment.
