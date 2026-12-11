(** Gilbarg and Trudinger (2001), Lemma 7.3, p. 150.
    The multiindex commutation on smooth tests used to transfer
    differentiation through the convolution in (7.17). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP
  NormOpenDomainLaws FiniteCoordinates SymmetricMultiIndices
  SymmetricMonomialTuples Distributions DistributionIteratedDerivative
  EllipticGlobalSmoothing ContinuousMultilinearSealed NormAffineDilationDifferentials
  NormRegularityOperations SmoothCompactSet SmoothTestRepresentation
  FiniteNormEquivalence SmoothingKernelSealed SmoothingDilationSealed
  SmoothingDilationSmooth SmoothingDilationNonzeroRadius InnerMetric
  NormHigherDifferentialUP NormHigherDifferentialLocal NormHigherMultiPartialUP
  TestMultiindexDerivativeIdentification
  EuclideanLebesgueDimensions MeasureSubsetIntegral SummableRealFunctionUP
  EllipticFiniteTestIntegrals RealSubsetIntegralAgreement.
From GT2001 Require Import WeakDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WholeSpaceTests.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation DT := (@distribution_test_space R X R^o _ _ GX GS setT hFull).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o _ _ GX GS
  setT hFull _ _ (@distribution_smooth_laws R X R^o _ _ GX GS setT hFull)
  _ (@distribution_smooth_derivative_laws R X R^o _ _ GX GS setT hFull)).
Local Notation smooth := (@elliptic_scalar_test_smoothing R n).

(** Source for [mollification_iterated_test_derivative]: the
    derivative of the convolution in the proof of Lemma 7.3,
    iterated along the list of directions. *)
Local Lemma mollification_iterated_test_derivative (e : R) (s : seq X) (phi : DT) :
  0 < e -> Q s (smooth e phi) = smooth e (Q s phi).
Proof.
move=> he; elim: s => [|v s ih] /=.
- by rewrite !hom_of_linearE.
- rewrite ih.
  exact: elliptic_scalar_test_smoothing_directional.
Qed.

(** Source for [gt_7_3_multiindex_test_commutation]: the test
    identity for the multiindex alpha in the proof of (7.17).
    For the local weak-derivative application the translated kernel
    must also have support inside the domain. *)
Theorem gt_7_3_multiindex_test_commutation (e : R) i
    (alpha : symmetric_indices n i) (phi : DT) :
  0 < e ->
  let s := symmetric_monomial_tuple (@coordinate_basis R n) alpha in
  Q s (smooth e phi) = smooth e (Q s phi).
Proof. exact: mollification_iterated_test_derivative. Qed.

End WholeSpaceTests.

Section LocalKernel.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation GX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation phi := (@SmoothingKernel.value R n).
Local Notation psi := (@SmoothingDilation.value R n phi).

(** Source for [gt_7_3_interior_kernel_test]: the translated
    mollifier used as a test in the proof of (7.17), p. 150.
    The centre x is far enough inside U that the closed ball
    of radius h is contained in U. *)
Theorem gt_7_3_interior_kernel_test (h : R) (x : X) :
  0 < h -> (forall y, NX (y-x) <= h -> U y) ->
  exists v : DT, forall y, U y -> tv v y = psi h (x-y).
Proof.
move=> hh hInside.
pose K := @Build_smooth_compact_set R X NX GX U [set y | NX (y-x) <= h]
  hInside (@finite_norm_closed_ball_compact R X n (@coordinate_basis R n)
    (@coordinate_basisP R n) NX GX x h).
pose f y := psi h (x-y).
pose Z j := @ContinuousMultilinear.space R j X R^o NX NS GX GS.
pose ez j := @ContinuousMultilinear.evaluation R j X R^o NX NS GX GS.
pose ZN j := @ContinuousMultilinear.norm R j X R^o NX NS GX GS.
pose hZ j := @ContinuousMultilinear.laws R j X R^o NX NS GX GS.
have hSmooth := @smoothing_dilation_smooth R n phi (@SmoothingKernel.laws R n)
  psi (@SmoothingDilation.laws R n phi) h hh.
have hFull := @norm_class_infinity_affine_dilation R X R^o NX NS GX GS
  Z ez ZN hZ (psi h) (-1) x hSmooth.
have e : (fun y : X => psi h ((-1 : R)*:y+x)) = f.
  by apply: funext=> y; rewrite /f scaleN1r addrC.
rewrite e in hFull.
apply: (@smooth_test_represents_compact_function R X R^o NX NS GX GS
  U E ev hE K f).
- move=> j; exact: (@norm_class_open_restriction R X R^o NX NS GX GS
    setT U f j (fun _ _ => Logic.I) hU (hFull j)).
- move=> y hy; rewrite /f; case: (eqVneq (psi h (x-y)) 0)=> // hNonzero.
  exfalso.
  have hr := @smoothing_dilation_nonzero_radius R n phi psi
    (@SmoothingKernel.laws R n) (@SmoothingDilation.laws R n phi) h hh (x-y) hNonzero.
  apply: hy; change (NX (y-x) <= h).
  by rewrite -opprB (real_seminorm_negate GX.1); exact: ltW hr.
Qed.

End LocalKernel.

Section WeakConvolution.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation K := (@SmoothingDilation.value R n (@SmoothingKernel.value R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation d := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hd := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X R^o NX NS GX GS).
Local Notation ez := (fun j => @ContinuousMultilinear.evaluation R j X R^o NX NS GX GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X R^o NX NS GX GS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X R^o NX NS GX GS).

(** Source for [gt_7_3_weak_convolution_identity]: Lemma 7.3,
    p. 150, the integration by parts in (7.17). The first integral
    uses the indicated classical derivative of the kernel and
    the second uses the weak derivative of the original function.
    Both integrals are finite and have the same value. *)
Theorem gt_7_3_weak_convolution_identity (h : R) x i
    (alpha : symmetric_indices n i) (u w : X -> R) (jet : X -> Z i) :
  0 < h -> (forall y, NX (y-x) <= h -> U y) ->
  @has_weak_derivative R n U hU i alpha u w ->
  (forall z, has_norm_higher_differential NX ez ZN setT (K h) i z (jet z)) ->
  exists a : R,
    is_measure_subset_integral Leb U (real_total_integrand
      (fun y : T => u y * ez i (norm_multi_partial_arguments R alpha) (jet (x-y)))) a%:E /\
    is_measure_subset_integral Leb U (real_total_integrand
      (fun y : T => w y * K h (x-y))) a%:E.
Proof.
move=> hh hInside [_ _ hWeak] hJet.
have [phi hPhi] := @gt_7_3_interior_kernel_test R n U hU h x hh hInside.
pose s := symmetric_monomial_tuple (@coordinate_basis R n) alpha.
pose q := (-1 : R)^+i.
pose dK y := ez i (norm_multi_partial_arguments R alpha) (jet (x-y)).
pose Q := @distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE d hd.
have hDerivative y : U y -> tv (Q s phi) y = q * dK y.
  move=> hy.
  have hAffine := @norm_higher_differential_affine_dilation R X R^o
    NX NS GX GS Z ez ZN hZ (K h) (-1) x i jet hJet y.
  have e z : (-1 : R)*:z+x = x-z by rewrite scaleN1r addrC.
  have hDomains z : U z -> (setT z <-> U z) by move=> hz; split.
  have hFunctions z : U z -> setT z -> K h ((-1 : R)*:z+x) = tv phi z.
    by move=> hz _; rewrite e hPhi.
  have hLocal := (@norm_higher_differential_local_agreement R X R^o NX NS
    GX GS Z ez ZN hZ i setT U U (fun z => K h ((-1 : R)*:z+x)) (tv phi)
    hU hDomains hFunctions
    y hy _).1 hAffine.
  have hActual : has_norm_multi_partial NX ez ZN U (tv phi) alpha y
      ((q * dK y)%R : R^o).
    exists (q *: jet (x-y)); split.
      by move: hLocal; rewrite e.
    by rewrite linearZ.
  have hTest := @test_multiindex_derivative_graph R n R^o NX NS GX GS
    U hU E ev hE d hd i alpha phi y hy.
  exact: (@norm_multi_partial_unique R n R^o NX NS GX GS Z ez ZN hZ
    U (tv phi) i alpha y _ _ hTest hActual).
have [a [ha hb]] := hWeak phi.
have hScale := elliptic_test_subset_integral_scale (@euclidean_lebesgue_is_measure R n) q ha.
have hq : q*q = 1 by rewrite /q -exprMn mulNr mulrN mul1r opprK expr1n.
exists (q*a); split.
- apply: (real_subset_integral_agreement _ hScale)=> y hy.
  have e : q * (u y * (q * dK y)) = (q*q) * (u y * dK y) by ring.
  by rewrite hDerivative // e hq mul1r.
- apply: (real_subset_integral_agreement _ hb)=> y hy.
  by rewrite hPhi.
Qed.
End WeakConvolution.
