(** Federer (1969), 5.2.6, p. 540. Once a smooth
    scalar density represents a distribution, its
    actual derivative represents the derivative of
    that distribution. The compact test support
    reduces the identity to the product rule and
    the integral of a compactly supported derivative. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets constructive_ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext InnerNorm HilbertFormCompactness
  RealNormUP NormMetric NormDifferentialUP NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialScalarProduct NormBoundedLinearTopology NormClassOneUP NormClassOneDirectionalField
  NormRegularity NormRegularityLocal NormRegularityOperations NormRegularityBilinear SmoothCompactSet
  Distributions DistributionDirectionalDerivative SmoothTestSpaces SmoothTestEvaluation SmoothFunctionSupport
  EllipticDistributionLimitUP EllipticScalarGradient EllipticScalarTestValues
  CompactScalarDirectionalIntegralZero MeasureIntegralUP MeasureSubsetIntegral
  RealSubsetIntegralGraph SummableRealFunctionUP SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticDensityDifferentialAction.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation dv := (@distribution_value R X R^o NX NS GX GS U hU).
Local Notation DP v := (@distribution_test_directional_derivative R X R^o NX NS GX GS U hU E ev hE D hD v).
Local Notation Der v := (@distribution_directional_derivative R X R^o NX NS GX GS U hU E ev hE D hD v).
Variables (f : X -> R^o) (T : DD).

(** Source for [elliptic_density_directional_action]:
    the derivative representation implicit in the
    conclusion of Federer 5.2.6, pp. 540–541. This is
    the local integration-by-parts rule of 4.1.1,
    p. 346, on the actual open domain of the density. *)
Theorem elliptic_density_directional_action (v : X) :
  norm_class GX GS U f 1%N ->
  @is_elliptic_scalar_distribution_density R m U hU T f ->
  @is_elliptic_scalar_distribution_density R m U hU (Der v T)
    (fun x => elliptic_scalar_gradient U f x v).
Proof.
move=> hf hT p.
have [K hK] := smooth_test_support_bound hE p.
pose C := @Build_smooth_compact_set R X NX GX setT (smooth_compact_carrier K)
  (fun _ _ => Logic.I) (smooth_compact_is_compact K).
pose g x := f x*tv p x.
have hOff x : ~ smooth_compact_carrier C x -> g x=0.
  move=> hx.
  have h := (smooth_function_compact_support_iff hE K (smooth_test_inclusion hE p)).1 hK x hx.
  change (tv p x=0) in h; by rewrite /g h mulr0.
have hp := smooth_test_value_smooth hE p 1%N.
have hCls : norm_class GX GS U g 1%N :=
  @norm_class_scalar_product R X R^o NX NS GX GS U f (tv p) 1%N hf hp.
have hGlob : norm_class GX GS setT g 1%N.
  apply: norm_class_local_representatives=> x _.
  case: (pselect (U x))=> hx.
  - exists U,g; split; first exact hx.
    split; first by move=> y _.
    split; first exact hCls.
    by move=> y _.
  - pose V := (~` (smooth_compact_carrier C))%classic.
    have hO : @open XT V := closed_openC
      (compact_closed (@metric_hausdorff R XT) (smooth_compact_is_compact C)).
    have hInt y (hy : V y) : norm_domain_interior NX V y.
      apply: (norm_domain_interior_neighbourhood GX V y).2.
      by rewrite openE in hO; exact: hO y hy.
    exists V,(fun _ => (0:R^o)); split.
    + by move=> h; exact: hx (smooth_compact_in_domain K x h).
    + split; first by [].
      split; first exact: norm_class_constant hInt.
      by move=> y hy; rewrite hOff.
have [G hG] := (@norm_class_firstP R X R^o NX NS GX GS setT g).1 hGlob.
have hGAt x := @norm_class_one_differential R X R^o NX NS setT g G hG x Logic.I.
have hZero := @compact_scalar_directional_integral_zero R X NX GX m
  (@coordinate_basis R m) (@coordinate_basisP R m) mu hm
  (@euclidean_distribution_measure_borel R m) (@euclidean_distribution_measure_compact_finite R m)
  (@euclidean_distribution_measure_translation R m) C g G v hG hOff.
pose q x := f x*tv (DP v p) x.
pose a := dv T (DP v p).
have hQoff x : ~ U x -> q x=0.
  move=> hx.
  have h := @smooth_test_value_outside R X R^o NX NS GX GS U E ev hE (DP v p) x hx.
  change (tv (DP v p) x=0) in h; by rewrite /q h mulr0.
have hQ := (@real_subset_integral_total R X mu U q q a%:E (fun _ _ => erefl _) hQoff).1 (hT (DP v p)).
have hSubtract := @real_total_integral_subtract R X mu hm (fun x => G x v) q 0 a hZero hQ.
rewrite sub0r in hSubtract.
have hRule x (hx : U x) : G x v-q x=elliptic_scalar_gradient U f x v*tv p x.
  have [L hL] := (@norm_class_firstP R X R^o NX NS GX GS U f).1 hf.
  have [P hP] := (@norm_class_firstP R X R^o NX NS GX GS U (tv p)).1 hp.
  have hLx := @norm_class_one_differential R X R^o NX NS U f L hL x hx.
  have hPx := @norm_class_one_differential R X R^o NX NS U (tv p) P hP x hx.
  have hProduct := @norm_differential_scalar_product R X R^o NX NS GX GS U f (tv p)
    x (L x) (P x) hLx hPx.
  have hGx := @norm_differential_restrict R X R^o NX NS setT U g x (G x)
    (fun _ _ => Logic.I) (@hU x hx) (hGAt x).
  have hEq := norm_differential_unique GX GS hGx hProduct.
  have hPv := @elliptic_test_directional_gradient R m U hU p x v hx.
  rewrite (elliptic_scalar_gradient_correct hPx) in hPv.
  rewrite hEq /q hPv /scalar_vector_product_linear_term hom_addE hom_compE hom_scaleE
    (elliptic_scalar_gradient_correct hLx).
  change (L x v*tv p x+f x*P x v-f x*P x v=L x v*tv p x).
  ring.
have hEnd x : ~ U x -> G x v-q x=0.
  move=> hx.
  have hC : ~ smooth_compact_carrier C x by move=> h; exact: hx (smooth_compact_in_domain K x h).
  rewrite (@norm_differential_zero_off_compact R X R^o NX NS GX GS C g G hOff hGAt x hC)
    hom_zeroE hQoff // subrr.
  reflexivity.
have hEval := @distribution_directional_derivative_evaluation R X R^o NX NS GX GS
  U hU E ev hE D hD v T p.
change (dv (Der v T) p = -a) in hEval.
change (is_measure_subset_integral mu U (real_total_integrand (fun x =>
  elliptic_scalar_gradient U f x v*tv p x)) (dv (Der v T) p)%:E).
rewrite hEval.
exact: (@real_subset_integral_total R X mu U _ (fun x => G x v-q x)
  (-a)%:E hRule hEnd).2 hSubtract.
Qed.
End EllipticDensityDifferentialAction.
