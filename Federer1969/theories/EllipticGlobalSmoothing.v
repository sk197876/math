(** Federer (1969), 5.2.6, pp. 540–541. Specialise the
    regularization of 4.1.2, pp. 347–348, to a scalar
    distribution. The test convolution and the smooth
    density use exactly the same sealed unit kernel. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerNorm HilbertFormCompactness EuclideanLebesgueDimensions RealNormUP NormMetric
  NormDifferentialUP NormDifferentialDirectional NormOpenDomainLaws ScalarNormMetricCompleteness LocalUniquenessExample
  NormRegularity NormRegularityLinearMaps NormClassOneUP NormDifferentialFiniteCalculus
  Distributions DistributionIntegralByParts EuclideanDistributionMeasureContext
  SmoothTestSpaces SmoothTestEvaluation SmoothFunctionSpaceUP SmoothFunctionSpaceLaws
  ContinuousMultilinearSealed TestDirectionalValues SmoothDirectionalEvaluation
  SmoothFirstOrderSealed SmoothSmoothingFirstOrderCommutation DistributionSmoothingTestLimit
  SmoothingKernelUP SmoothingKernelSealed SmoothingDilationUP SmoothingDilationSealed
  SmoothingDilationSmooth SmoothingDilationNonzeroRadius
  SmoothSmoothingFamilyUP SmoothSmoothingFamilySealed TestSmoothingFamilySealed
  TranslatedKernelTestUP TranslatedKernelTestExistence SmoothedDistributionExistence
  SmoothedDistributionUP DistributionIntegralFieldUP ContinuousRealDual ContinuousDualSealed
  ContinuousDualUP ContinuousDualNorm RealFunctionalNormUP MeasureIntegralUP SummableRealFunctionUP
  SmoothingConvolutionUP CompactConvolutionSupport ScalarVectorIntegralIdentification
  MeasureVectorIntegralUP PartialFunctionBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticGlobalSmoothing.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS setT hFull).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS setT hFull).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS setT hFull).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS setT hFull).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS setT hFull).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS setT hFull).
Local Notation DD := (@distribution_space R X R^o NX NS GX GS setT hFull).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS setT hFull).
Local Notation dv := (@distribution_value R X R^o NX NS GX GS setT hFull).
Local Notation DP v := (@distribution_test_directional_derivative R X R^o NX NS GX GS setT hFull E ev hE D hD v).
Local Notation deriv v := (@distribution_directional_derivative R X R^o NX NS GX GS setT hFull E ev hE D hD v).
Local Notation phi := (@SmoothingKernel.value R m).
Local Notation hPhi := (@SmoothingKernel.laws R m).
Local Notation psi := (@SmoothingDilation.value R m phi).
Local Notation hPsi := (@SmoothingDilation.laws R m phi).
Local Notation hBanach := (@scalar_norm_metric_complete R).
Local Notation hSep := (@scalar_norm_separable R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation P := (@SmoothSmoothingFamily.value R m R^o NS GS hBanach hSep
  E ev hE phi hPhi psi hPsi).
Local Notation hP := (@SmoothSmoothingFamily.laws R m R^o NS GS hBanach hSep
  E ev hE phi hPhi psi hPsi).

(** Source for [elliptic_scalar_test_smoothing]: the convolution
    of the test by the positive-scale kernel in Federer 5.2.6,
    p. 541, before restricting the result to the original ball. *)
Definition elliptic_scalar_test_smoothing :=
  @TestSmoothingFamily.value R m R^o NS GS E ev hE phi hPhi psi hPsi P hP.

(** Source for [elliptic_scalar_test_smoothing_inclusion]: the
    compactly supported test convolution is the original
    smooth-function convolution, Federer 5.2.6, p. 541. *)
Lemma elliptic_scalar_test_smoothing_inclusion e :
  0 < e -> forall p : DT, smooth_test_inclusion hE (elliptic_scalar_test_smoothing e p) =
    P e (smooth_test_inclusion hE p).
Proof. exact: (@TestSmoothingFamily.laws R m R^o NS GS E ev hE phi hPhi psi hPsi P hP e). Qed.

(** Source for [elliptic_scalar_test_smoothing_integral]: the
    test convolution in Federer 5.2.6, p. 541, uses the same
    Lebesgue integral and kernel as 4.1.2, p. 347. *)
Theorem elliptic_scalar_test_smoothing_integral e (p : DT) x :
  0 < e -> is_measure_integral mu (real_total_integrand (fun y => psi e (x-y)*tv p y))
    (tv (elliptic_scalar_test_smoothing e p) x)%:E.
Proof.
move=> he; apply: scalar_vector_integral_identification.
change (is_measure_vector_integral mu
  (partial_function_total (fun y => (psi e (x-y)*:ev (smooth_test_inclusion hE p) y
    : real_norm_metric_space GS))) (ev (smooth_test_inclusion hE (elliptic_scalar_test_smoothing e p)) x)).
rewrite (elliptic_scalar_test_smoothing_inclusion he).
exact (hP he (smooth_test_inclusion hE p) x).
Qed.

(** Source for [elliptic_scalar_test_smoothing_support]: the
    zero-extension convolution in Federer 5.2.6, p. 541,
    lies in the radius-e enlargement of the original support. *)
Lemma elliptic_scalar_test_smoothing_support e (p : DT) (K C : set X) :
  0 < e ->
  (forall x y, K y -> NX (x-y) <= e -> C x) ->
  (forall y, ~ K y -> tv p y = 0) ->
  forall x, ~ C x -> tv (elliptic_scalar_test_smoothing e p) x = 0.
Proof.
move=> he hThick hZero.
have hOff := @smoothing_dilation_zero_beyond_radius R m phi psi hPhi hPsi e he.
apply: (@compact_convolution_support_bound R X R^o NX NS GS mu
  (euclidean_lebesgue_is_measure R m) K C e (psi e) (tv p)
  (tv (elliptic_scalar_test_smoothing e p)) hOff hThick hZero).
move=> x.
change (is_measure_vector_integral mu
  (partial_function_total (fun y => (psi e (x-y)*:ev (smooth_test_inclusion hE p) y
    : real_norm_metric_space GS))) (ev (smooth_test_inclusion hE (elliptic_scalar_test_smoothing e p)) x)).
rewrite (elliptic_scalar_test_smoothing_inclusion he).
exact (hP he (smooth_test_inclusion hE p) x).
Qed.

(** Source for [elliptic_scalar_test_smoothing_directional]:
    the commutation used for the weak equation in Federer
    5.2.6, p. 541. The first order operator is the actual
    differential evaluated at the fixed direction. *)
Theorem elliptic_scalar_test_smoothing_directional e (p : DT) (v : X) :
  0 < e -> DP v (elliptic_scalar_test_smoothing e p) = elliptic_scalar_test_smoothing e (DP v p).
Proof.
move=> he.
pose L := @ContinuousMultilinear.evaluation R 1%N X R^o NX NS GX GS [ffun _ : 'I_1 => v].
have hL := @first_derivative_directional_evaluation_bound R X R^o NX NS GX GS v.
pose Op := @SmoothFirstOrder.operator R X R^o R^o NX NS NS GX GS GS
  setT E E ev ev hE hE D hD L hL.
have hOp := @SmoothFirstOrder.laws R X R^o R^o NX NS NS GX GS GS
  setT E E ev ev hE hE D hD L hL.
have hInc q : smooth_test_inclusion hE (DP v q) = Op (smooth_test_inclusion hE q).
  apply: (smooth_function_extensional hE)=> x _.
  rewrite /Op (hOp (smooth_test_inclusion hE q) x Logic.I).
  exact: (@distribution_test_directional_derivative_value R X R^o NX NS GX GS
    setT hFull E ev hE D hD v q x Logic.I).
have hComm := @smooth_smoothing_first_order_commutation R m R^o R^o NS NS GS GS
  hBanach hSep hBanach E E ev ev hE hE D hD L hL phi psi hPhi hPsi P P hP hP
  e he (smooth_test_inclusion hE p).
apply: (smooth_test_values_extensional hE)=> x _.
change (ev (smooth_test_inclusion hE (DP v (elliptic_scalar_test_smoothing e p))) x =
        ev (smooth_test_inclusion hE (elliptic_scalar_test_smoothing e (DP v p))) x).
by rewrite hInc !elliptic_scalar_test_smoothing_inclusion // hInc hComm.
Qed.

(** Source for [elliptic_scalar_test_smoothing_limit]: the
    scalar weak limit used in the last paragraph of Federer
    5.2.6, p. 541, is the original limit from 4.1.2, p. 347. *)
Theorem elliptic_scalar_test_smoothing_limit (T : DD) (p : DT) (a : R) :
  0 < a -> exists d : R, 0 < d /\ forall e, 0 < e -> e < d ->
    `|dv T (elliptic_scalar_test_smoothing e p) - dv T p| < a.
Proof.
exact: (@distribution_smoothing_test_limit R m R^o NS GS hBanach hSep E ev hE D hD
  phi hPhi psi hPsi P hP elliptic_scalar_test_smoothing elliptic_scalar_test_smoothing_inclusion
  (dv T) (continuous_real_dual_member_continuous T) p a).
Qed.

(** Source for [elliptic_smoothed_scalar_density]: the smooth
    scalar density whose action on each compact test equals
    the original distribution applied to its convolution,
    Federer 5.2.6, pp. 540–541. The same whole-space formula
    applies to the compactly localized distribution. *)
Theorem elliptic_smoothed_scalar_density (T : DD) (e : R) :
  0 < e -> exists (g : X -> R^o) (G : X -> Hom X R^o),
    norm_class_all_orders GX GS setT g /\ is_norm_class_one_field NX NS setT g G /\
    (forall p : DT,
      is_measure_integral mu (real_total_integrand (fun x => g x * tv p x))
        (dv T (elliptic_scalar_test_smoothing e p))%:E) /\
    forall v (p : DT),
      is_measure_integral mu (real_total_integrand (fun x => G x v * tv p x))
        (dv (deriv v T) (elliptic_scalar_test_smoothing e p))%:E.
Proof.
move=> he.
pose YD := @ContinuousDual.space R R^o NS GS.
pose ed := @ContinuousDual.evaluation R R^o NS GS.
pose DN := @ContinuousDual.norm R R^o NS GS.
have hYD := @ContinuousDual.laws R R^o NS GS.
pose hNorm := continuous_dual_norm_is_norm hYD.
have hSmooth := @smoothing_dilation_smooth R m phi hPhi psi hPsi e he.
have hOff := @smoothing_dilation_zero_beyond_radius R m phi psi hPhi hPsi e he.
have [B hB] := @translated_kernel_tests_exists R m R^o NS GS E ev hE (psi e) hSmooth e hOff.
have hCont := continuous_real_dual_member_continuous T.
have [A [hA [f [hf [_ hInt]]]]] :=
  @smoothed_distribution_exists_with_density R m R^o NS GS hBanach hSep
    E ev hE D hD (psi e) hSmooth e hOff (ltW he) B hB
    (P e) (hP he) (elliptic_scalar_test_smoothing e)
    (elliptic_scalar_test_smoothing_inclusion he) (dv T) hCont YD ed DN hYD.
pose evalOne := @HomMap R (Hom R^o R^o) R^o (fun L => L 1)
  (introT (asboolP _) (hom_eval_linear (1 : R^o))).
pose F := hom_comp evalOne ed.
have hF : norm_bounded_linear DN NS F.
  exists 1; split; first exact: ler01.
  move=> a; rewrite hom_compE mul1r.
  have h := real_functional_norm_bound (continuous_dual_norm_laws hYD a) 1.
  change (is_true (`|ed a 1| <= DN a * `|1:R|)) in h.
  by rewrite normr1 mulr1 in h.
pose g x := F (f x).
have hg : norm_class_all_orders GX GS setT g.
  move=> j; exact: (@norm_class_postcompose_linear R X YD R^o NX DN NS
    GX hNorm GS setT f F j hF (hf j)).
have [Df hDf] := (@norm_class_firstP R X YD NX DN GX hNorm setT f).1 (hf 1%N).
have [G hG] := (@norm_class_firstP R X R^o NX NS GX GS setT g).1 (hg 1%N).
have hValues x z : G x z = F (Df x z).
  have hDerivative := @norm_class_one_differential R X YD NX DN setT f Df hDf x Logic.I.
  have hActual := @norm_class_one_differential R X R^o NX NS setT g G hG x Logic.I.
  have hProj := norm_differential_postcompose GX hDerivative hF.
  by rewrite (norm_differential_unique GX GS hActual hProj) hom_compE.
have hEval (a : YD) (y : R^o) : ed a y = F a * y.
  rewrite /F hom_compE /= mulrC -[y in ed _ y]mulr1.
  change (ed a (y *: (1:R^o)) = y *: (ed a 1)).
  exact: (linearZ_LR (hom_as_linear (ed a)) y 1).
exists g,G; split=> //; split=> //; split.
- move=> p; have hi := hInt p.
  rewrite (hA p) in hi.
  have hFunctions : (fun x => ed (f x) (tv p x)) = (fun x => g x * tv p x).
    by apply: funext=> x; exact: hEval.
  by rewrite -hFunctions.
- move=> v p.
  have hDirection := @distribution_integral_derivative_action R X R^o NX NS GX GS YD ed DN hYD
    m (@coordinate_basis R m) (@coordinate_basisP R m) mu (euclidean_lebesgue_is_measure R m)
    (@euclidean_distribution_measure_borel R m) (@euclidean_distribution_measure_compact_finite R m)
    (@euclidean_distribution_measure_translation R m) f E ev hE D hD v A Df hInt hDf p.
  have hGraph : (fun x => ed (Df x v) (tv p x)) = (fun x => G x v * tv p x).
    by apply: funext=> x; rewrite hValues hEval.
  have hEvalA := @distribution_directional_derivative_evaluation R X R^o NX NS GX GS
    setT hFull E ev hE D hD v A p.
  have hEvalT := @distribution_directional_derivative_evaluation R X R^o NX NS GX GS
    setT hFull E ev hE D hD v T (elliptic_scalar_test_smoothing e p).
  change (dv (deriv v A) p = -dv A (DP v p)) in hEvalA.
  change (dv (deriv v T) (elliptic_scalar_test_smoothing e p) =
    -dv T (DP v (elliptic_scalar_test_smoothing e p))) in hEvalT.
  rewrite hEvalT elliptic_scalar_test_smoothing_directional //.
  rewrite -(@hA (DP v p)) -hEvalA -hGraph.
  exact: hDirection.
Qed.
End EllipticGlobalSmoothing.
