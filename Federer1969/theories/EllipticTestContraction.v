(** Federer (1969), 5.2.6, p. 541. Convolution of
    a compact smooth scalar test with the original
    nonnegative unit kernel contracts its Lebesgue
    square norm. All inner and outer integrals are
    the original ones. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormRegularity NormClassZeroTopology NormRegularityBilinear NormCompactScalarSummability
  ScalarNormExtendedEmbedding RealMetricBackground MeasureIntegralUP MeasureIntegralUniqueness
  BorelFunctionUP BorelFunctionBasic SummableRealFunctionUP RealTranslationIntegral
  SmoothCompactSet SmoothCompactThickening SmoothTestSpaces SmoothTestEvaluation
  SmoothFunctionSupport Distributions SmoothingKernelSealed SmoothingDilationSealed
  SmoothingDilationSmooth SmoothingDilationIntegral SmoothingDilationNonzeroRadius
  SmoothingReflectedWeight TranslatedKernelTestExistence
  EllipticGlobalSmoothing EllipticKernelProduct EllipticSmoothingSquareFubini.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticTestContraction.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation S := (real_line_metric R).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS setT hFull).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS setT hFull).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS setT hFull).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation phi := (@SmoothingKernel.value R m).
Local Notation hPhi := (@SmoothingKernel.laws R m).
Local Notation psi := (@SmoothingDilation.value R m phi).
Local Notation hPsi := (@SmoothingDilation.laws R m phi).

(** Source for [elliptic_scalar_test_smoothing_square_contraction]:
    the square of the norm of Phi_epsilon * w is at most
    the square of the norm of w, the Fubini calculation in
    Federer 5.2.6, p. 541. This is the full-space identity
    for the zero-extended original tests. *)
Theorem elliptic_scalar_test_smoothing_square_contraction (e : R) (p : DT) :
  0 < e -> exists a b : R,
    is_measure_integral mu (real_total_integrand (fun x => (tv p x)^+2)) a%:E /\
    is_measure_integral mu (real_total_integrand (fun x => (tv (@elliptic_scalar_test_smoothing R m e p) x)^+2)) b%:E /\
    b <= a.
Proof.
move=> he.
pose q := @elliptic_scalar_test_smoothing R m e p.
have hSmooth := @smoothing_dilation_smooth R m phi hPhi psi hPsi e he.
have hPos := @smoothing_dilation_nonnegative R m phi hPhi psi hPsi e he.
have hOff := @smoothing_dilation_zero_beyond_radius R m phi psi hPhi hPsi e he.
have hK1 := @smoothing_dilation_integral_one R m phi psi hPhi hPsi e he.
have hR1 := @smoothing_reflected_weight_integral_one R m phi psi hPhi hPsi e he.
have hRef := @smoothing_reflected_weight_smooth R m phi psi hPhi hPsi e he.
have hRow x : is_measure_integral mu (real_total_integrand (fun y => psi e (x-y))) (1:R)%:E.
  have h := @real_translation_integral R X mu hm (-x) (fun y => psi e (-y)) 1
    (@euclidean_distribution_measure_translation R m (-x)) hR1.
  have hEq : (fun y : X => psi e (-(y+-x))) = (fun y => psi e (x-y)).
    by apply: funext=> y; rewrite opprB.
  by rewrite hEq in h.
have hCol y : is_measure_integral mu (real_total_integrand (fun x => psi e (x-y))) (1:R)%:E.
  exact: (@real_translation_integral R X mu hm (-y) (psi e) 1
    (@euclidean_distribution_measure_translation R m (-y)) hK1).
have hTV (w : DT) : norm_class_all_orders GX GS setT (tv w).
  exact: (smooth_test_value_smooth hE w).
have hSquared (w : DT) : norm_class GX GS setT (fun x => (tv w x)^+2) 0%N.
  have h := @norm_class_scalar_product R X R^o NX NS GX GS setT (tv w) (tv w) 0%N (hTV w 0%N) (hTV w 0%N).
  have heq : (fun x => tv w x *: tv w x) = (fun x => (tv w x)^+2).
    by apply: funext=> x; rewrite expr2.
  by rewrite -heq.
pose Sum (C : smooth_compact_set GX setT) := @norm_compact_scalar_summable R X NX GX mu hm
  (@euclidean_distribution_measure_borel R m) (@euclidean_distribution_measure_compact_finite R m) C.
have hOffTest (w : DT) : exists C : smooth_compact_set GX setT,
    forall x, ~ smooth_compact_carrier C x -> tv w x = 0.
  have [C hC] := smooth_test_support_bound hE w.
  exists C; exact: ((smooth_function_compact_support_iff hE C _).1 hC).
have [K hK] := hOffTest p.
have [L hL] := hOffTest q.
have hK2 x : ~ smooth_compact_carrier K x -> (tv p x)^+2 = 0.
  by move=> hx; rewrite (hK x hx) expr0n.
have hL2 x : ~ smooth_compact_carrier L x -> (tv q x)^+2 = 0.
  by move=> hx; rewrite (hL x hx) expr0n.
have [a ha] := Sum K (fun x => (tv p x)^+2) (norm_class_continuous (hSquared p))
  hK2.
have [b hb] := Sum L (fun x => (tv q x)^+2) (norm_class_continuous (hSquared q))
  hL2.
have hFibre x : exists t : R, is_measure_integral mu
    (real_total_integrand (fun y => psi e (x-y)*(tv p y)^+2)) t%:E.
  have hShift := @translated_scalar_kernel_smooth R m (fun y => psi e (-y)) hRef x.
  have hEq : (fun y : X => psi e (-(y-x))) = (fun y => psi e (x-y)).
    by apply: funext=> y; rewrite opprB.
  rewrite hEq in hShift.
  have hProd := @norm_class_scalar_product R X R^o NX NS GX GS setT
    (fun y => psi e (x-y)) (fun y => (tv p y)^+2) 0%N (hShift 0%N) (hSquared p).
  apply: (Sum K _ (norm_class_continuous hProd))=> y hy.
  change ((psi e (x-y)* (tv p y)^+2 : R) = 0).
  by rewrite (hK y hy) expr0n mulr0.
have [C [_ hThick]] := @smooth_compact_thickening R X NX GX m (@coordinate_basis R m)
  (@coordinate_basisP R m) K e (ltW he).
have hCompact (D : smooth_compact_set GX setT) : @compact T (smooth_compact_carrier D).
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m))
    (smooth_compact_is_compact D).
  change (@compact T ((fun x : X => x) @` smooth_compact_carrier D)) in h.
  by rewrite image_id in h.
have hBorel (f : X -> R^o) : norm_class GX GS setT f 0%N -> is_borel_function (fun x : T => (f x : S)).
  move=> hf; apply: continuous_borel_function=> x.
  have hN : {for (x : XT), continuous (fun y : XT => (f y : real_norm_metric_space GS))} :=
    @norm_class_zero_continuous_at R X R^o NX NS GX GS setT f x (norm_class_continuous hf) Logic.I.
  apply: continuous_comp _ (@scalar_norm_real_identity_continuous R (f x)).
  exact: continuous_comp (@euclidean_distribution_inner_to_norm R m x) hN.
have hMeas := @elliptic_compact_kernel_square_measurable R m (psi e) (tv p)
  (smooth_compact_carrier C) (smooth_compact_carrier K)
  (hBorel (psi e) (hSmooth 0%N)) (hBorel (tv p) (hTV p 0%N)) (hCompact C) (hCompact K).
have hSupport x y : psi e (x-y)*(tv p y)^+2 <> 0 ->
    smooth_compact_carrier C x /\ smooth_compact_carrier K y.
  move=> h.
  case: (pselect (smooth_compact_carrier K y))=> hy.
  - split=> //; apply: hThick hy _.
    rewrite leNgt; apply/negP=> hr.
    by apply: h; rewrite (hOff (x-y) hr) mul0r.
  - by exfalso; apply: h; rewrite (hK y hy) expr0n mulr0.
have hBoth := @elliptic_smoothing_square_contraction R T mu hm (fun x y => psi e (x-y))
  (tv p) (tv q) a%:E b%:E (fun x y => hPos (x-y)) hRow hCol
  (fun x => @elliptic_scalar_test_smoothing_integral R m e p x he) hFibre ha hb (hMeas hSupport).
exists a,b; split; first exact: ha.
split; first exact: hb.
by rewrite lee_fin in hBoth.
Qed.
End EllipticTestContraction.
