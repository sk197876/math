(** Gilbarg and Trudinger (2001), Lemma 7.3, p. 150, equation (7.17),
    for the regularisation of a function truncated to a compact subset C
    of Omega, together with the support property used in the remark of
    §7.5, p. 154, that functions of W^{1,p}(Omega) with compact support
    belong to W^{1,p}_0(Omega). The construction is that of
    MollificationCompactInterior.v, taken for a family of weak
    derivatives at once. If u vanishes on Omega outside a set K, the
    regularisation and its multiindex derivatives vanish at every point
    whose closed h-ball misses K. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormDifferentialUP EuclideanLebesgueDimensions
  RealMetricBackground ScalarNormMetricCompleteness LocalUniquenessExample
  LocallyIntegrableVectorFieldUP MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealArithmetic
  RealSubsetIntegralGraph SummableRealFunctionUP NormHigherMultiPartialUP
  SymmetricMultiIndices ContinuousMultilinearSealed
  CompactSmoothConvolutionExistence CompactSmoothConvolutionSmoothness
  SmoothingConvolutionUP ScalarVectorIntegralIdentification
  SmoothingKernelSealed SmoothingDilationSealed SmoothingDilationSmooth
  SmoothingDilationNonzeroRadius.
From GT2001 Require Import WeakDerivative Mollification ConvolutionMultiPartial
  LocalMollification.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactSupportMollification.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun s : R^o => `|s|).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation Z :=
  (fun i => @ContinuousMultilinear.space R i X R^o NX NS GX GS).
Local Notation ev :=
  (fun i => @ContinuousMultilinear.evaluation R i X R^o NX NS GX GS).
Local Notation ZN :=
  (fun i => @ContinuousMultilinear.norm R i X R^o NX NS GX GS).
Local Notation phi := (@SmoothingKernel.value R n).
Local Notation psi := (@SmoothingDilation.value R n phi).
Variable U : set NT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation SubInt f a :=
  (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).

(** Source for [vanishing_integral_value]: the integral of the zero
    function is zero, Federer 2.4.4, p. 82, by homogeneity with the
    coefficient zero. *)
Local Lemma vanishing_integral_value (f : X -> R) a :
  (forall z, f z = 0) ->
  is_measure_integral Leb (real_total_integrand f) a%:E -> a = 0.
Proof.
move=> h0 hf.
have hz := real_total_integral_scale hLeb 0 hf.
have e : (fun z => 0 * f z) = f by apply: funext=> z; rewrite h0 mulr0.
rewrite e mul0r in hz.
exact: EFin_inj (measure_integral_unique hf hz).
Qed.

(** Source for [gt_7_3_compact_mollification_support]: Lemma 7.3,
    p. 150, equation (7.17), for the regularisation of u truncated to a
    compact subset C of Omega, and for a family w of weak derivatives
    of u of the same order. The proof is that of
    [gt_7_3_compact_mollification]. The last assertion is the support
    property behind the remark of §7.5, p. 154: the kernel of (7.13)
    vanishes beyond the radius h, and so does its derivative. *)
Theorem gt_7_3_compact_mollification_support (C K : set NT) (h : R) i
    (I : Type) (alpha : I -> symmetric_indices n i) (u : X -> R)
    (w : I -> X -> R) :
  0 < h -> compact C -> C `<=` U ->
  (forall z, U z -> ~ K z -> u z = 0) ->
  @locally_integrable R n U u ->
  (forall j, @has_weak_derivative R n U hU i (alpha j) u (w j)) ->
  exists (g : X -> R) (q : I -> X -> R),
    [/\ norm_class_all_orders GX GS setT g,
      forall j y, has_norm_multi_partial NX ev ZN setT g (alpha j) y (q j y),
      forall y, (forall z, NX (z-y) <= h -> C z) ->
        SubInt (fun z => u z * psi h (y-z)) (g y) /\
        forall j, SubInt (fun z => w j z * psi h (y-z)) (q j y) &
      forall y, (forall z, NX (z-y) <= h -> ~ K z) ->
        g y = 0 /\ forall j, q j y = 0].
Proof.
move=> hh hC hCU hOff hu hWeak.
pose F := gt_7_3_compact_truncation C u.
have hField : @is_locally_integrable_vector_field R X R^o NX NS GX GS Leb F.
  exact: (@gt_7_3_compact_truncation_integrable R n U C u hC hCU hu).
have hk0 := @SmoothingKernel.laws R n.
have hkD := @SmoothingDilation.laws R n phi.
have hK := @smoothing_dilation_smooth R n phi hk0 psi hkD h hh.
have hPsiOff z : h < NX z -> psi h z = 0.
  exact: (@smoothing_dilation_zero_beyond_radius R n phi psi hk0 hkD h hh).
have hComplete := @scalar_norm_metric_complete R.
have hSep := @scalar_norm_separable R.
have [g hg] := @compact_smooth_convolution_exists R n R^o NS GS hComplete hSep
  F hField (psi h) hK h hPsiOff.
have hSmooth := @compact_smooth_convolution_smooth R n R^o NS GS hComplete hSep
  F hField (psi h) h g hK hPsiOff hg.
have [Kjet [hKjet _]] := (hK i).2.
have [Gjet [hGjet _]] := (hSmooth i).2.
pose theta j y := ev i (norm_multi_partial_arguments R (alpha j)) (Kjet y).
pose q j y := ev i (norm_multi_partial_arguments R (alpha j)) (Gjet y).
have hTheta j y :
    has_norm_multi_partial NX ev ZN setT (psi h) (alpha j) y (theta j y).
  by exists (Kjet y); split=> //; exact: hKjet y Logic.I.
have hQ j y : has_norm_multi_partial NX ev ZN setT g (alpha j) y (q j y).
  by exists (Gjet y); split=> //; exact: hGjet y Logic.I.
have hConv j := @gt_7_3_convolution_multi_partial R n R^o NS GS
  hComplete F hSep hField (psi h) hK h hPsiOff g hg i (alpha j) (theta j)
  (q j) (hTheta j) (hQ j).
exists g, q; split=> //.
- move=> y hSupport.
  have hLocal (Kf : X -> R) a :
      (forall z, h < NX z -> Kf z = 0) ->
      is_measure_integral Leb
        (real_total_integrand (fun z => Kf (y-z) * F z)) a%:E ->
      SubInt (fun z => u z * Kf (y-z)) a.
    move=> hZero hInt.
    apply: (@real_subset_integral_total R T Leb U (fun z => u z*Kf (y-z))
      (fun z => Kf (y-z)*F z) a%:E _ _).2 hInt.
    - move=> z hz; rewrite /F /gt_7_3_compact_truncation; case: pselect=> hzC.
        exact: mulrC.
      have hzR : h < NX (z-y).
        rewrite ltNge; apply/negP=> hzNear; exact: hzC (hSupport z hzNear).
      have hzR' : h < NX (y-z) by rewrite (real_seminorm_subtract GX.1 y z).
      by rewrite (hZero _ hzR') !mulr0.
    - move=> z hz; rewrite /F /gt_7_3_compact_truncation; case: pselect=> hzC.
        by exfalso; exact: hz (hCU z hzC).
      by rewrite mulr0.
  split.
    exact: (@hLocal (psi h) (g y) hPsiOff
      (@scalar_vector_integral_identification R T Leb _ _ (hg y))).
  move=> j.
  have [hThetaOff hConvJ] := hConv j.
  have hqY := @hLocal (theta j) (q j y) hThetaOff
    (@scalar_vector_integral_identification R T Leb _ _ (hConvJ y)).
  have hInsideY z hz := hCU z (hSupport z hz).
  have [a [ha hb]] := @gt_7_3_weak_convolution_identity R n U hU h y i
    (alpha j) u (w j) Kjet hh hInsideY (hWeak j) (fun z => hKjet z Logic.I).
  have e : (q j y : R) = a := EFin_inj (measure_integral_unique hqY ha).
  by rewrite e.
move=> y hFar.
have hF0 z : NX (y-z) <= h -> F z = 0.
  move=> hz; rewrite /F /gt_7_3_compact_truncation; case: pselect=> hzC //.
  apply: hOff; first exact: hCU z hzC.
  by apply: hFar; rewrite (real_seminorm_subtract GX.1 z y).
have hVanish (Kf : X -> R) a :
    (forall z, h < NX z -> Kf z = 0) ->
    is_measure_integral Leb
      (real_total_integrand (fun z => Kf (y-z) * F z)) a%:E -> a = 0.
  move=> hZero; apply: vanishing_integral_value=> z.
  case: (lerP (NX (y-z)) h)=> hz.
  - by rewrite (hF0 z hz) mulr0.
  - by rewrite (hZero _ hz) mul0r.
split.
  exact: (hVanish (psi h) (g y) hPsiOff
    (@scalar_vector_integral_identification R T Leb _ _ (hg y))).
move=> j.
have [hThetaOff hConvJ] := hConv j.
exact: (hVanish (theta j) (q j y) hThetaOff
  (@scalar_vector_integral_identification R T Leb _ _ (hConvJ y))).
Qed.
End CompactSupportMollification.
