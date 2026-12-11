(** Federer (1969), 5.2.2, p. 533. A nonnegative scalar
    test of mass one can be placed in any sufficiently
    small ball of the original open set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormMetric NormRegularity
  NormRegularityOperations GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  FiniteNormEquivalence EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  Distributions SmoothTestSpaces SmoothTestEvaluation SmoothTestRepresentation SmoothCompactSet
  SmoothingKernelSealed SmoothingKernelUP SmoothingDilationSealed SmoothingDilationUP
  SmoothingDilationSmooth SmoothingDilationSupport SmoothingDilationIntegral
  TranslatedKernelTestExistence FunctionLatticeUP CompactSupportFunctionUP
  MeasureIntegralUP SummableRealFunctionUP RealTranslationIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PositiveTest.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hI := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hI).
Local Notation GX := (inner_norm_real_norm hI).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun x : R^o => `|x|).
Local Notation XT := (real_norm_metric_space GX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation E := (@distribution_smooth_space R X R^o _ _ GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o _ _ GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o _ _ GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o _ _ GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o _ _ GX GS U hU).
Local Notation mu := (@euclidean_lebesgue_measure R m).

(** Source for [elliptic_positive_unit_test]: supporting
    the compact test selected in Federer 5.2.2, p. 533.
    Translate and rescale the unit kernel of 4.1.2,
    pp. 346–347, and realise it in the original test space. *)
Theorem elliptic_positive_unit_test (b : X) (r : R) :
  0 < r -> [set x | NX (x-b) <= r] `<=` U ->
  exists psi : DT, (forall x, 0 <= tv psi x) /\
    (forall x, r <= NX (x-b) -> tv psi x=0) /\
    is_measure_integral mu (real_total_integrand (tv psi)) (1 : R)%:E.
Proof.
move=> hr hBU.
pose phi := @SmoothingKernel.value R m.
have hPhi := @SmoothingKernel.laws R m.
pose family := @SmoothingDilation.value R m phi.
have hFamily := @SmoothingDilation.laws R m phi.
have hSmooth := @smoothing_dilation_smooth R m phi hPhi family hFamily r hr.
have hSupport := @smoothing_dilation_support_radius R m phi hPhi family hFamily r hr.
have hZero x : r <= NX x -> family r x = 0.
  move=> hx.
  apply: (@real_function_zero_off_support R XT (family r) x).
  move=> hs; have h : NX x < r := hSupport x hs.
  by move: h; rewrite ltNge hx.
have hPos x : 0 <= family r x.
  rewrite /family (@hFamily r hr x).
  apply: mulr_ge0; last exact: (@smoothing_kernel_nonnegative R m phi hPhi (r^-1 *: x)).
  by rewrite invr_ge0 exprn_ge0 ?ltW.
pose chi x := family r (x-b).
have hGlobal := @translated_scalar_kernel_smooth R m (family r) hSmooth b.
have hLocal : norm_class_all_orders GX GS U chi.
  move=> j; exact: (@norm_class_open_restriction R X R^o NX NS GX GS
    setT U chi j (fun _ _=>Logic.I) hU (hGlobal j)).
pose K := @Build_smooth_compact_set R X NX GX U [set x | NX (x-b) <= r] hBU
  (@finite_norm_closed_ball_compact R X m (@coordinate_basis R m)
    (@coordinate_basisP R m) NX GX b r).
have hOff x : ~ smooth_compact_carrier K x -> chi x=0.
  move=> hx; apply: hZero.
  rewrite leNgt; apply/negP=> hn; exact: (hx (ltW hn)).
have [psi hPsi] := @smooth_test_represents_compact_function R X R^o NX NS GX GS
  U E ev hE K chi hLocal hOff.
have he : tv psi = chi.
  apply: funext=> x; case: (pselect (U x))=> hx; first exact: hPsi.
  change (smooth_test_value hE psi x = chi x).
  rewrite (@smooth_test_value_outside R X R^o NX NS GX GS U E ev hE psi x hx).
  symmetry; apply: hOff=> hK; exact: hx (hBU x hK).
have hMass := @smoothing_dilation_integral_one R m phi family hPhi hFamily r hr.
have hTranslate := @real_translation_integral R X mu
  (euclidean_lebesgue_is_measure R m) (-b) (family r) 1
  (@euclidean_distribution_measure_translation R m (-b)) hMass.
exists psi; rewrite he; split; first by move=> x; exact: hPos.
split.
- by move=> x hx; exact: hZero.
- exact: hTranslate.
Qed.
End PositiveTest.
