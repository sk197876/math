(** Federer (1969), 5.2.6, p. 541. The regularized test
    commutes with differentiation and contracts the
    square norm on the original domain. Both statements
    use zero extension into the original whole-space
    convolution of 4.1.2, pp. 347–348. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness EuclideanLebesgueDimensions RealNormUP NormDifferentialUP
  NormOpenDomainLaws Distributions SmoothTestSpaces SmoothTestEvaluation
  TestZeroExtensionSealed TestZeroExtensionLaws TestZeroExtensionDirectional
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP RealSubsetIntegralGraph LatticeL1ApproximationLaws
  EllipticGlobalSmoothing EllipticTestContraction EllipticGradientTestBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LocalConvolutionTests.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation E U hU := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev U hU := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE U hU := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D U hU := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD U hU := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT U hU := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv U hU := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation DP U hU v := (@distribution_test_directional_derivative R X R^o NX NS GX GS
  U hU (E U hU) (ev U hU) (hE U hU) (D U hU) (hD U hU) v).
Local Notation J U hU := (@TestZeroExtension.operator R X R^o NX NS GX GS U%classic setT hFull
  (fun _ _ => Logic.I) (E U hU) (E setT hFull) (ev U hU) (ev setT hFull)
  (hE U hU) (hE setT hFull)).
Local Notation hJ U hU := (@TestZeroExtension.laws R X R^o NX NS GX GS U%classic setT hFull
  (fun _ _ => Logic.I) (E U hU) (E setT hFull) (ev U hU) (ev setT hFull)
  (hE U hU) (hE setT hFull)).

(** Source for [elliptic_test_extension_value]: the
    zero extension in Federer 5.2.6, p. 541, agrees
    everywhere with the zero-valued representative of
    each original test from 4.1.1. *)
Lemma elliptic_test_extension_value (U : set X)
    (hU : forall x, U x -> norm_domain_interior NX U x) (p : DT U hU) :
  tv setT hFull (J U hU p) = tv U hU p.
Proof.
apply: funext=> x.
exact: (@test_zero_extension_value R X R^o NX NS GX GS U setT
  (E U hU) (E setT hFull) (ev U hU) (ev setT hFull)
  (hE U hU) (hE setT hFull) (J U hU) (hJ U hU) p x).
Qed.

Variables U V : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall x, V x -> norm_domain_interior NX V x).
Variable e : R.

(** Source for [is_elliptic_local_test_convolution]: the
    convolution of a test on the inward ball by the
    original radius-e kernel, Federer 5.2.6, p. 541.
    Its zero extension agrees with the whole-space result. *)
Definition is_elliptic_local_test_convolution (p : DT V hV) (q : DT U hU) :=
  J U hU q = @elliptic_scalar_test_smoothing R m e (J V hV p).

(** Source for [elliptic_local_test_convolution_unique]:
    the local test Phi_epsilon * phi in Federer 5.2.6,
    p. 541, is determined by the values of the convolution. *)
Lemma elliptic_local_test_convolution_unique (p : DT V hV) (q q' : DT U hU) :
  is_elliptic_local_test_convolution p q ->
  is_elliptic_local_test_convolution p q' -> q = q'.
Proof.
move=> hq hq'.
have hFullEqual : J U hU q = J U hU q' by rewrite hq hq'.
apply: (smooth_test_values_extensional (hE U hU))=> x _.
change (tv U hU q x = tv U hU q' x).
by rewrite -(@elliptic_test_extension_value U hU q) hFullEqual
  (@elliptic_test_extension_value U hU q').
Qed.

(** Source for [elliptic_local_test_convolution_directional]:
    the first weak equation calculation on Federer 5.2.6,
    p. 541. Differentiating the original convolution is
    equivalent to convolving the differentiated test. *)
Lemma elliptic_local_test_convolution_directional (p : DT V hV) (q : DT U hU) (v : X) :
  0 < e -> is_elliptic_local_test_convolution p q ->
  is_elliptic_local_test_convolution (DP V hV v p) (DP U hU v q).
Proof.
move=> he hq.
have hEder W hW (w : DT W hW) :=
  @test_zero_extension_directional_commutes R X R^o NX NS GX GS W setT hW
    (fun _ _ => Logic.I) (E W hW) (E setT hFull) (ev W hW) (ev setT hFull)
    (hE W hW) (hE setT hFull) (D W hW) (D setT hFull) (hD W hW) (hD setT hFull)
    (J W hW) (hJ W hW) hFull v w.
rewrite /is_elliptic_local_test_convolution hEder.
change (J U hU q = @elliptic_scalar_test_smoothing R m e (J V hV p)) in hq.
by rewrite (hEder V hV p) hq (@elliptic_scalar_test_smoothing_directional R m e (J V hV p) v he).
Qed.

(** Source for [elliptic_local_test_convolution_square]:
    the last inequality for the test norm on p. 541 of
    Federer 5.2.6. The exact integration sets are V
    before convolution and U after convolution. *)
Lemma elliptic_local_test_convolution_square (p : DT V hV) (q : DT U hU) :
  0 < e -> is_elliptic_local_test_convolution p q ->
  exists a b : R, 0 <= b /\ b <= a /\
    is_measure_subset_integral mu V (real_total_integrand (fun x => (tv V hV p x)^+2)) a%:E /\
    is_measure_subset_integral mu U (real_total_integrand (fun x => (tv U hU q x)^+2)) b%:E.
Proof.
move=> he hq.
have [a [b [hp [hqI hab]]]] :=
  @elliptic_scalar_test_smoothing_square_contraction R m e (J V hV p) he.
rewrite (@elliptic_test_extension_value V hV p) in hp.
change (J U hU q = @elliptic_scalar_test_smoothing R m e (J V hV p)) in hq.
rewrite -hq (@elliptic_test_extension_value U hU q) in hqI.
have hOff W hW (w : DT W hW) x : ~ W x -> (tv W hW w x)^+2 = 0.
  move=> hx; have h := @smooth_test_value_outside R X R^o NX NS GX GS W (E W hW) (ev W hW)
    (hE W hW) w x hx.
  change (tv W hW w x = 0) in h.
  by rewrite h expr0n.
have hb := @elliptic_total_integral_le R X mu (euclidean_lebesgue_is_measure R m)
  (fun _ => 0) (fun x => (tv U hU q x)^+2) 0 b
  (real_total_zero_integral (euclidean_lebesgue_is_measure R m)) hqI
  (fun x => sqr_ge0 (tv U hU q x)).
have hSubset W hW (w : DT W hW) z :=
  (@real_subset_integral_total R X mu W (fun x => (tv W hW w x)^+2)
    (fun x => (tv W hW w x)^+2) z (fun _ _ => erefl _) (hOff W hW w)).2.
exists a,b; split=> //; split=> //; split.
- exact: (hSubset V hV p _ hp).
- exact: (hSubset U hU q _ hqI).
Qed.
End LocalConvolutionTests.
