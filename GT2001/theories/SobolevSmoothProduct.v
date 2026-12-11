(** Gilbarg and Trudinger (2001), §7.3, (7.18), pp. 150–151.
    For a bounded smooth multiplier with bounded first partials,
    multiplication of the compact test gives the signed identity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP NormRegularity NormClassOneUP Distributions
  DistributionIteratedDerivative SymmetricMonomialTuples
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity RealSubsetIntegralAgreement SummableRealFunctionUP SummableRealArithmetic
  MeasurableFunctionUP TotalScalarLpUP TotalScalarLpClosure TotalScalarArithmetic
  TotalLpPairingBound TotalScalarPairingValue LpConjugatePair ConjugateExponents.
From GT2001 Require Import WeakDerivative SobolevLocalIntegrability SobolevCompactTestLp
  SobolevTraceGradientApproximation.
From GT2001 Require Import SobolevProductTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakCoefficientProduct.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hm (U : set T)).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE D hD).
Local Notation diff i theta := (tv (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex i)) theta)).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Sub f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).
Variables (p mass : R).
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation M f := (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation q := (finite_conjugate_exponent p).
Local Notation Prod a f := (fun x : X => a x*f x).

Local Lemma gt_7_18_bounded_scalar_multiply_lp (a f : X -> R) B :
  0 <= B -> (forall x, `|a x| <= B) -> M a -> L f -> L (Prod a f).
Proof.
move=> hB hBound hA hf.
have hBf := @total_scalar_lp_scale R T mu hMu p%:E B f hf.
have hAf := @measurable_total_scalar_product R T mu hMu a f hA hf.2.1.
apply: (@total_scalar_lp_domination R T mu hMu p%:E _ _ hBf hAf)=> x.
by rewrite !normrM (ger0_norm hB); exact: (ler_wpM2r (normr_ge0 _) (hBound x)).
Qed.

Local Lemma gt_7_18_product_test_integral (f : X -> R) (theta : DT) :
  L f -> exists c, Int (Prod f (tv theta)) c.
Proof.
move=> hf.
have hq : 1 < q := finite_conjugate_exponent_strict hp.
have hPair : is_lp_conjugate_pair p%:E q%:E by left; exists p.
have hPhi := @gt_7_24_smooth_test_lp R m U hU theta q (ltW hq).
have [c [hc _]] := @total_lp_pairing_integral_bound R T mu hMu p%:E q%:E
  f (tv theta) hPair hf hPhi.
by exists c.
Qed.

Theorem gt_7_18_weak_smooth_coefficient_product
    (a u w : X -> R^o) (Da : X -> Hom X R^o) (i : 'I_m) (B C : R) :
  norm_class_all_orders GX GS U a -> is_norm_class_one_field NX NS U a Da ->
  0 <= B -> 0 <= C ->
  (forall x, `|a x| <= B) -> (forall x, `|Da x (ex i)| <= C) ->
  M a -> M (fun x => Da x (ex i)) -> L u -> L w ->
  has_weak_derivative hU (gt_one_coordinate_multiindex i) u w ->
  L (Prod a u) /\ L (fun x => a x*w x+Da x (ex i)*u x) /\
  has_weak_derivative hU (gt_one_coordinate_multiindex i) (Prod a u)
    (fun x => a x*w x+Da x (ex i)*u x).
Proof.
move=> hA hDa hB hC hBa hCa ha hdA hu hw [_ _ hWeak].
pose g := Prod a u.
pose v := Prod a w.
pose e := Prod (fun x => Da x (ex i)) u.
have hg : L g := gt_7_18_bounded_scalar_multiply_lp hB hBa ha hu.
have hv : L v := gt_7_18_bounded_scalar_multiply_lp hB hBa ha hw.
have he : L e := gt_7_18_bounded_scalar_multiply_lp hC hCa hdA hu.
have hve := @total_scalar_lp_add R T mu hMu p%:E v e hv he.
split=> //; split=> //.
split.
- exact: (@gt_7_22_lp_locally_integrable R m U p mass g hp hMass0 hMass hg).
- exact: (@gt_7_22_lp_locally_integrable R m U p mass _ hp hMass0 hMass hve).
move=> theta.
have [thetaA [hTheta hDiff]] := @gt_7_18_smooth_coefficient_test_product R m U hU a Da hA hDa theta.
have [b [hTest hWeakTest]] := hWeak thetaA.
have [c hc] := gt_7_18_product_test_integral theta he.
have hConv f z := @restricted_integral_zero_extension_iff R T Leb hm U (real_total_integrand f) z%:E hUM.
have hSub := real_total_integral_subtract hMu ((hConv _ b).2 hTest) hc.
have hPlus := real_total_integral_add hMu ((hConv _ _).2 hWeakTest) hc.
exists (b-c); split.
- apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ ((hConv _ _).1 hSub))=> x hx.
  have eD := @hDiff i x hx.
  change (u x*diff i thetaA x-e x*tv theta x = g x*diff i theta x).
  by rewrite eD /e /g; ring.
have eSign : (-1)^+1*b+c = (-1)^+1*(b-c) by rewrite !expr1; ring.
rewrite eSign in hPlus.
apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ ((hConv _ _).1 hPlus))=> x hx.
change (w x*tv thetaA x+e x*tv theta x = (v x+e x)*tv theta x).
by rewrite (@hTheta x hx) /v; ring.
Qed.
End WeakCoefficientProduct.
