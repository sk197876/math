(** Gilbarg and Trudinger (2001), Lemma 7.3, p. 150.
    Interior mollification uses an integrable compact truncation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormRegularityOperations NormRegularityLocal NormHigherDifferentialLocal NormDifferentialUP EuclideanLebesgueDimensions FiniteNormEquivalence
  FiniteCoordinates EuclideanDistributionMeasureContext
  RealMetricBackground ScalarNormMetricCompleteness LocalUniquenessExample
  CompleteMetricUP VectorDaniellHypotheses TopologicalBorel BorelFunctionUP BorelFunctionBasic
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialFunctionExtensionality
  MeasurableFunctionUP MeasurableTotalBasic MeasureUP MeasureSubsetIntegral MeasureRestriction
  RestrictedFunctionMeasurability RestrictedIntegralIdentity FiniteBorelProductRestriction
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasureIntegralAbsolute PartialAbsolutePartsGraph
  SummableRealFunctionUP GloballySummableFieldLocalIntegrability LocallyIntegrableVectorFieldUP
  RealSubsetIntegralGraph RealSubsetIntegralAgreement
  NormClassHigherUP NormHigherMultiPartialUP SymmetricMultiIndices SymmetricIndexBounds
  ContinuousMultilinearSealed CompactSmoothConvolutionExistence CompactSmoothConvolutionSmoothness
  SmoothingConvolutionUP ScalarVectorIntegralIdentification SmoothingKernelSealed
  SmoothingDilationSealed SmoothingDilationSmooth SmoothingDilationNonzeroRadius.
From GT2001 Require Import WeakDerivative Mollification ConvolutionMultiPartial.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactTruncation.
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
Local Notation S := (real_line_metric R).
Local Notation NSpace := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).

Variable U : set NT.

Definition gt_7_3_compact_truncation (C : set X) (u : X -> R) (y : X) :=
  if pselect (C y) then u y else 0.

(** The compact truncation in the local mollification of 7.3, p. 150.
    Local integrability supplies the globally summable norm needed to
    compute convolutions involving the truncated input. *)
Lemma gt_7_3_compact_truncation_integrable (C : set NT) (u : X -> R) :
  compact C -> C `<=` U -> @locally_integrable R n U u ->
  @is_locally_integrable_vector_field R X R^o NX NS GX GS Leb
    (gt_7_3_compact_truncation C u).
Proof.
move=> hC hCU [hUm hUs].
pose F := gt_7_3_compact_truncation C u.
have hCm : measure_measurable Leb (C : set T).
  apply: euclidean_distribution_measure_borel.
  exact: closed_borel_set (compact_closed (@metric_hausdorff R NT) hC).
have hCu := @measurable_function_for_restricted_measure R T S
  (measure_restrict Leb (U : set T)) (measure_restrict_is_measure hLeb U)
  C (partial_function_total (u : T -> S)) hUm.
rewrite (measure_restrict_nested_subset Leb hCU) in hCu.
have hF := @restricted_measurable_zero_extension R T S Leb hLeb 0 C
  (partial_function_total (u : T -> S)) hCm hCu.
have hEq : partial_function_zero_extension (0 : S) C
    (partial_function_total (u : T -> S)) = partial_function_total (F : T -> S).
  apply: partial_function_graph_extensionality=> y a.
  change (partial_function_graph (partial_function_zero_extension (0 : S) C
    (partial_function_total (u : T -> S))) y a <-> F y = a).
  rewrite /F /gt_7_3_compact_truncation; case: (pselect (C y))=> hy.
  - exact: (partial_function_zero_extension_on _ _ _ hy).
  - by rewrite partial_function_zero_extension_off //; split=> ->.
rewrite hEq in hF.
have hId : is_borel_function (fun x : S => (x : NSpace)).
  exact: continuous_borel_function (@scalar_line_to_norm_continuous R).
have hFN := @measurable_total_borel_postcomposition R T S NSpace Leb hLeb
  (F : T -> S) (fun x : S => (x : NSpace)) hF hId.
have [a ha] := hUs C hC hCU.
have hSub := (@restricted_integral_zero_extension_iff R T Leb hLeb C
  (real_total_integrand u) a%:E hCm).1 ha.
have hOn y : C y -> F y = u y.
  by move=> hy; rewrite /F /gt_7_3_compact_truncation; case: pselect.
have hOff y : ~ C y -> F y = 0.
  by move=> hy; rewrite /F /gt_7_3_compact_truncation; case: pselect.
have hSigned := (@real_subset_integral_total R T Leb C u F a%:E hOn hOff).1 hSub.
have [b hb] := @measure_summable_absolute_value R T Leb hLeb
  (real_total_integrand F) (ex_intro _ a hSigned).
have hNorm : is_measure_integral Leb (real_total_integrand (fun y => `|F y|)) b%:E.
  apply: (measure_integral_graph_equivalent _ hb)=> y z.
  rewrite /partial_extended_function_absolute_value real_total_integrand_graph.
  split=> [[t [ht htz]]|hz].
    have hft := (real_total_integrand_graph _ _ _).1 ht.
    by rewrite -hft abse_EFin in htz.
  exists (F y)%:E; split; first exact/real_total_integrand_graph.
  by rewrite abse_EFin.
exact: (@globally_summable_field_locally_integrable R n R^o NS GS F b hFN hNorm).
Qed.
End CompactTruncation.

Section InteriorMollification.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation Z := (fun i => @ContinuousMultilinear.space R i X R^o NX NS GX GS).
Local Notation ev := (fun i => @ContinuousMultilinear.evaluation R i X R^o NX NS GX GS).
Local Notation ZN := (fun i => @ContinuousMultilinear.norm R i X R^o NX NS GX GS).
Local Notation phi := (@SmoothingKernel.value R n).
Local Notation psi := (@SmoothingDilation.value R n phi).
Variable U : set NT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.

(** Lemma 7.3, p. 150, equation (7.17). On an interior neighbourhood
    the mollification is smooth and its classical multiindex derivative
    is the mollification of the weak derivative. The compact cut has
    radius r, leaving a margin r-h around the evaluation centre. *)
Theorem gt_7_3_local_mollification (x : X) (h r : R) i
    (alpha : symmetric_indices n i) (u w : X -> R) :
  0 < h -> h < r -> (forall y, NX (y-x) <= r -> U y) ->
  @has_weak_derivative R n U hU i alpha u w ->
  exists g q : X -> R,
    norm_class_all_orders GX GS setT g /\
    (forall y, has_norm_multi_partial NX ev ZN setT g alpha y (q y)) /\
    forall y, NX (y-x) < r-h ->
    is_measure_subset_integral Leb (U : set T)
      (real_total_integrand (fun z => u z * psi h (y-z))) (g y)%:E /\
    is_measure_subset_integral Leb (U : set T)
      (real_total_integrand (fun z => w z * psi h (y-z))) (q y)%:E.
Proof.
move=> hh hr hInside hWeak.
pose C : set NT := [set z | NX (z-x) <= r].
pose F := gt_7_3_compact_truncation C u.
have hC : compact C := @finite_norm_closed_ball_compact R X n (@coordinate_basis R n)
  (@coordinate_basisP R n) NX GX x r.
have [hu _ _] := hWeak.
have hField : @is_locally_integrable_vector_field R X R^o NX NS GX GS Leb F.
  exact: (@gt_7_3_compact_truncation_integrable R n U C u hC hInside hu).
have hk0 := @SmoothingKernel.laws R n.
have hkD := @SmoothingDilation.laws R n phi.
have hK := @smoothing_dilation_smooth R n phi hk0 psi hkD h hh.
have hOff z : h < NX z -> psi h z = 0.
  exact: (@smoothing_dilation_zero_beyond_radius R n phi psi hk0 hkD h hh).
have hComplete := @scalar_norm_metric_complete R.
have hSep := @scalar_norm_separable R.
have [g hg] := @compact_smooth_convolution_exists R n R^o NS GS hComplete hSep
  F hField (psi h) hK h hOff.
have hSmooth := @compact_smooth_convolution_smooth R n R^o NS GS hComplete hSep
  F hField (psi h) h g hK hOff hg.
have [Kjet [hKjet _]] := (hK i).2.
have [Gjet [hGjet _]] := (hSmooth i).2.
pose theta y := ev i (norm_multi_partial_arguments R alpha) (Kjet y).
pose q y := ev i (norm_multi_partial_arguments R alpha) (Gjet y).
have hTheta y : has_norm_multi_partial NX ev ZN setT (psi h) alpha y (theta y).
  exists (Kjet y); split=> //; exact: hKjet y Logic.I.
have hQ y : has_norm_multi_partial NX ev ZN setT g alpha y (q y).
  exists (Gjet y); split=> //; exact: hGjet y Logic.I.
have [hThetaOff hConv] := @gt_7_3_convolution_multi_partial R n R^o NS GS
  hComplete F hSep hField (psi h) hK h hOff g hg i alpha theta q hTheta hQ.
exists g,q; split=> //; split=> // y hy.
have hSupport z : NX (z-y) <= h -> C z.
  move=> hz; have e : z-x = (z-y)+(y-x) by rewrite addrA subrK.
  apply: ltW; rewrite /C /= e.
  apply: le_lt_trans (inner_norm_triangle hX _ _) _.
  apply: le_lt_trans (lerD hz (lexx (NX (y-x)))) _.
  lra.
have hLocal (K : X -> R) a :
    (forall z, h < NX z -> K z = 0) ->
    is_measure_integral Leb (real_total_integrand (fun z => K (y-z) * F z)) a%:E ->
    is_measure_subset_integral Leb (U : set T)
      (real_total_integrand (fun z => u z * K (y-z))) a%:E.
  move=> hZero hInt.
  apply: (@real_subset_integral_total R T Leb U (fun z => u z*K (y-z))
    (fun z => K (y-z)*F z) a%:E _ _).2 hInt.
  - move=> z hz; rewrite /F /gt_7_3_compact_truncation; case: pselect=> hzC.
      exact: mulrC.
    have hzR : h < NX (z-y).
      rewrite ltNge; apply/negP=> hzNear; exact: hzC (hSupport z hzNear).
    have hzR' : h < NX (y-z) by rewrite (real_seminorm_subtract GX.1 y z).
    by rewrite (hZero _ hzR') !mulr0.
  - move=> z hz; rewrite /F /gt_7_3_compact_truncation; case: pselect=> hzC.
      by exfalso; exact: hz (hInside z hzC).
    by rewrite mulr0.
have hgY := @hLocal (psi h) (g y) hOff (@scalar_vector_integral_identification R T Leb _ _ (hg y)).
have hqY := @hLocal theta (q y) hThetaOff (@scalar_vector_integral_identification R T Leb _ _ (hConv y)).
split; first exact hgY.
have hInsideY z hz := hInside z (hSupport z hz).
have [a [ha hb]] := @gt_7_3_weak_convolution_identity R n U hU h y i alpha u w
  Kjet hh hInsideY hWeak (fun z => hKjet z Logic.I).
have e : (q y : R) = a := EFin_inj (measure_integral_unique hqY ha).
by rewrite e.
Qed.
(** The interior domain of the mollification, with the strict margin
    between the kernel radius and the complement of the source domain. *)
Definition gt_7_3_interior_domain (h : R) : set X :=
  [set x | exists r : R, h < r /\ forall y, NX (y-x) <= r -> U y].

Local Lemma inside_margin h x r y :
  (forall z, NX (z-x) <= r -> U z) -> NX (y-x) < r-h ->
  gt_7_3_interior_domain h y.
Proof.
move=> hIn hy.
exists (r-NX (y-x)); split; first by lra.
move=> z hz; apply: hIn.
have e : z-x = (z-y)+(y-x) by rewrite addrA subrK.
rewrite e; apply: le_trans (inner_norm_triangle hX _ _) _.
lra.
Qed.

Local Lemma margin_interior h x r y :
  NX (y-x) < r-h ->
  norm_domain_interior NX [set z | NX (z-x) < r-h] y.
Proof.
move=> hy.
exists (r-h-NX (y-x)); split; first by rewrite subr_gt0.
move=> a ha; change (NX (y+a-x) < r-h).
rewrite addrAC; apply: le_lt_trans (inner_norm_triangle hX _ _) _.
lra.
Qed.

(** Lemma 7.3, p. 150, on the full interior domain.
    The local formulas agree on overlaps by uniqueness of the actual
    integrals, so their classical derivatives belong to one mollification. *)
Theorem gt_7_3_mollification (h : R) i (alpha : symmetric_indices n i)
    (u w : X -> R) :
  0 < h -> @has_weak_derivative R n U hU i alpha u w ->
  exists g q : X -> R,
    norm_class_all_orders GX GS (gt_7_3_interior_domain h) g /\
    forall y, gt_7_3_interior_domain h y ->
    is_measure_subset_integral Leb (U : set T)
      (real_total_integrand (fun z => u z * psi h (y-z))) (g y)%:E /\
    is_measure_subset_integral Leb (U : set T)
      (real_total_integrand (fun z => w z * psi h (y-z))) (q y)%:E /\
    has_norm_multi_partial NX ev ZN (gt_7_3_interior_domain h) g alpha y (q y).
Proof.
move=> hh hWeak.
pose V := gt_7_3_interior_domain h.
pose uInt y a := is_measure_subset_integral Leb (U : set T)
  (real_total_integrand (fun z => u z * psi h (y-z))) a%:E.
pose wInt y a := is_measure_subset_integral Leb (U : set T)
  (real_total_integrand (fun z => w z * psi h (y-z))) a%:E.
have hLocal y : V y -> exists (O : set X) (G Q : X -> R),
    O y /\ O `<=` V /\ (forall z, O z -> norm_domain_interior NX O z) /\
    norm_class_all_orders GX GS setT G /\
    (forall z, O z -> uInt z (G z) /\ wInt z (Q z)) /\
    forall z, O z -> has_norm_multi_partial NX ev ZN setT G alpha z (Q z).
  move=> [r [hr hIn]].
  have [G [Q [hSmooth [hDiff hInt]]]] := gt_7_3_local_mollification hh hr hIn hWeak.
  exists [set z | NX (z-y) < r-h],G,Q; split.
    by rewrite /= subrr inner_norm0 subr_gt0.
  split; first by move=> z hz; exact: inside_margin hIn hz.
  split; first by move=> z hz; exact: margin_interior hz.
  by split=> //; split.
have hExists y : exists p : R * R, V y -> uInt y p.1 /\ wInt y p.2.
  have [hy|hy] := pselect (V y); last by exists (0,0).
  have [O [G [Q [hyO [_ [_ [_ [hInt _]]]]]]]] := hLocal y hy.
  by exists (G y,Q y); move=> _; exact: hInt y hyO.
have [p hp] := choice hExists.
pose g y := (p y).1.
pose q y := (p y).2.
have hAgree (O : set X) (G Q : X -> R) : O `<=` V ->
    (forall z, O z -> uInt z (G z) /\ wInt z (Q z)) ->
    forall z, O z -> G z = g z /\ Q z = q z.
  move=> hOV hInt z hz.
  have [hu hw] := hInt z hz.
  have [hg hq] := hp z (hOV z hz).
  split; [exact: EFin_inj (measure_integral_unique hu hg) |
    exact: EFin_inj (measure_integral_unique hw hq)].
exists g,q; split.
  move=> j; apply: norm_class_local_representatives=> y hy.
  have [O [G [Q [hyO [hOV [hO [hSmooth [hInt _]]]]]]]] := hLocal y hy.
  exists O,G; split=> //; split=> //; split.
    exact: (norm_class_open_restriction (fun _ _ => Logic.I) hO (hSmooth j)).
  by move=> z hz; exact: (@hAgree O G Q hOV hInt z hz).1.
move=> y hy; have [hg hq] := hp y hy; split=> //; split=> //.
have [O [G [Q [hyO [hOV [hO [_ [hInt hPartial]]]]]]]] := hLocal y hy.
have hMatch z hz := @hAgree O G Q hOV hInt z hz.
have [jet [hJet hValue]] := hPartial y hyO.
exists jet; split; last by rewrite -(hMatch y hyO).2.
have hDomains z : O z -> (setT z <-> V z) by move=> hz; split; [move=> _; exact: hOV z hz | done].
exact: (@norm_higher_differential_local_agreement R X R^o NX NS GX GS Z ev ZN
  (fun j => @ContinuousMultilinear.laws R j X R^o NX NS GX GS) i setT V O G g
  hO hDomains (fun z hz _ => (hMatch z hz).1) y hyO jet).1 hJet.
Qed.
End InteriorMollification.
