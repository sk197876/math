(** Federer (1969), 4.5.8, p. 482: the cutoff identity evaluated.
    For phi, chi in D^n(R^n), n = d + 1, with f_chi = 1 where
    f_phi <> 0, and omega in D^0(R^{n+1}) equal to 1 near the supports
    of beta_r = b_r Y_{n+1} (f_chi o p) and g_r = b_r (f_chi o p)
    (f_phi o p), the identity of NormalTopDensityIdentity.v becomes
      int f_phi(y) <S,p,y>(b_r Y_{n+1}) dL^n y = Q(g_r),
    Q = S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1}, because <S,p,y> is
    carried by p^{-1}{y} (4.3.1, p. 437) and 0-currents act by
    integration (4.1.5, p. 349).  Supplied proof detail of "T(phi) =
    [S restricted p^# phi](Y_{n+1})" (step P7 of PROGRESS.md). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  AlternatingForms AlternatingZero ExteriorGrading CurrentCoefficientNorms
  MultivectorDualUP
  MultivectorDualSealed CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalCurrentsUP FlatCurrentsUP
  LocallyNormalScalarContraction CurrentNormalOriginalFlat MeasureUP
  MeasureAlmostUP MeasureAlmostBasic EuclideanLebesgueDimensions LipschitzUP
  LipschitzConstantSealed OpenLocalLipschitzCompact SmoothCompactSet
  SmoothCompactExhaustionUP SmoothCompactExhaustionExistence SmoothTestSpaces
  SmoothTestEvaluation CurrentSupportGeometry CurrentTestFormProduct
  CurrentContraction CurrentScalarCutoffs CurrentLocalRepresentation
  CurrentRepresentableSmoothProducts MapSliceDefinition MapSliceSliceLaws
  MapSliceLocalFlat SlicePropertiesNormal NormalTopSlab NormalTopSlabForm
  NormalTopSliceBasic NormalTopCoefficient NormalTopForms NormalTopStatement
  NormalTopCutoffDerivative NormalTopDensityTests NormalTopPullbackForm
  NormalTopDensityContraction NormalTopSliceFormula NormalTopVolumeCoefficient
  NormalTopSliceNormal SlicePropertiesIntegral SlicePropertiesMassIntegral
  MapSliceContinuity CompactRepresentedCurrentMass BaireFunctions
  CurrentMassSealed MeasureIntegralUP PartialFunctionUP RealMetricBackground
  SmoothFormPullbackUP SmoothFormPullbackSealed CurrentDegreeTransport
  MapSliceSmoothContraction MapSliceBallForm NormalTopPullbackField
  NormalTopGauge ContinuousVectorFamily CompactContinuousVectorFields
  DistributionVariationDomain FunctionLatticeUP CompactSupportFunctionUP
  RealNormUP DistributionSubspaceTestValues PartialFunctionBasic
  SummableRealFunctionUP NormalTopDensityMass NormalTopDensityMixed
  NormalTopDensityIdentity NormalTopFunctional NormalTopIntegrable
  NormalTopSliceSupport NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP DistributionIntegralFieldUP
  NormalisedCurrentSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensityEvaluation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R (n + 1)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation DT m := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation hE m := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation inc m := (smooth_test_inclusion (hE m)).
Local Notation tval m := (@current_test_value R h2 (n + 1) setT hU m).
Local Notation tsupport m := (@current_test_support R h2 (n + 1) m setT hU).
Local Notation wedge0 m g psi :=
  (@current_test_form_product R h2 (n + 1) 0 m setT hU (inc 0 g) psi).
Local Notation one0 := (@zero_form R X R^o 1).
Local Notation contract0 m beta T :=
  (@current_contraction R h2 (n + 1) 0 m setT hU (inc 0 beta) T).
Local Notation actionX m := (@current_value R h2 (n + 1) setT hU m).

(** Source for [normal_top_test_fix_right]: g omega = g for scalar
    tests g, omega in D^0(R^{n+1}) with omega = 1 on a set containing
    spt g, Federer 4.1.7, p. 358 (the product of 0-forms), as used for
    the evaluation in 4.5.8, p. 482.  Supporting lemma. *)
Lemma normal_top_test_fix_right (g omega : DT 0) (V : set X) :
  (forall x, V x -> tval 0 omega x = one0) -> tsupport 0 g `<=` V ->
  wedge0 0 g omega = g.
Proof.
move=> hOne hSub.
apply: (smooth_test_values_extensional (hE 0)) => x hx.
change (tval 0 (wedge0 0 g omega) x = tval 0 g x).
rewrite map_slice_scalar_product_values //.
case: (pselect (V x)) => hVx.
  rewrite hOne // -[RHS]zero_form_valueK.
  set c := zero_form_value _.
  have h0 : @zero_form R X R^o 0 = 0.
    by rewrite -[RHS]zero_form_valueK.
  have -> : zero_form X c = zero_form X (c *: (1 : R^o) + 0).
    by rewrite addr0 [_ *: _]mulr1.
  by rewrite (@zero_form_linear _ X R^o c 1 0) h0 addr0.
have h0 := map_slice_test_value_outside hx (fun h => hVx (hSub x h)).
have hv : zero_form_value (0 : A_m X R^o 0) = 0 by [].
by rewrite h0 hv scale0r.
Qed.

Local Notation UT := (current_domain R (n + 1) setT).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation lnormal S :=
  (@is_locally_normal_current R h2 (n + 1) setT hU n S).
Local Notation p := (@normal_top_projection R n).
Local Notation hp := (@normal_top_projection_lipschitz R n).
Local Notation slice T hT y :=
  (@map_slice R h2 (n + 1) n 0 setT hU p hp T hT y).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation Y := (@normal_top_height R n).
Local Notation beta phi r := (@normal_top_density_test R h2 d phi r).
Local Notation gm phi chi r := (@normal_top_mixed_weight R h2 d phi chi r).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).

Variables (S : C n) (hS : lnormal S) (phi chi : DTZ n).
Hypothesis hchi : forall y, coef phi y != 0 -> coef chi y = 1.
Local Notation hL := (normal_top_locally_flat hS).
Local Notation Zy y := (normal_top_slice hL y).
Local Notation bY r := (fun x : UT =>
  normal_top_slab_cutoff r.+1 (set_val x) * Y (set_val x)).

(** Source for [normal_top_density_cutoff_identity]: for f_chi = 1
    where f_phi <> 0, int f_phi(y) <S,p,y>(b_r Y_{n+1}) dL^n y = Q(g_r)
    with g_r = b_r (f_chi o p) (f_phi o p) and
    Q = S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1}; this is 4.3.2 (1),
    p. 438, for S restricted b_r Y_{n+1} (f_chi o p), evaluated at a
    test omega = 1 near the supports (4.1.7, p. 358), with
    <S restricted beta,p,y> = <S,p,y> restricted beta and
    spt <S,p,y> in p^{-1}{y} (4.3.1, p. 437), in the proof of "T(phi)
    = [S restricted p^# phi](Y_{n+1})", Federer 4.5.8, p. 482.
    Supplied proof detail. *)
Lemma normal_top_density_cutoff_identity r :
  is_measure_integral Leb (real_total_integrand (fun y =>
    coef phi y * normal_top_extension (Zy y) (bY r)))
    (actionX 0 (normal_top_lower_current S) (gm phi chi r))%:E.
Proof.
have [K1 hK1] := smooth_test_support_bound (hE 0) (beta chi r).
have [K2 hK2] := smooth_test_support_bound (hE 0) (gm phi chi r).
pose K := @Build_smooth_compact_set R X NX hNX setT
  (smooth_compact_carrier K1 `|` smooth_compact_carrier K2) (fun x _ => I)
  (compactU (smooth_compact_is_compact K1) (smooth_compact_is_compact K2)).
have [omega [W [_ [hKW [_ hOne]]]]] :=
  @current_compact_scalar_cutoff R h2 (n + 1) setT hU K.
have hS1 : tsupport 0 (beta chi r) `<=` W.
  by move=> x hx; apply: hKW; left; apply: hK1.
have hS2 : tsupport 0 (gm phi chi r) `<=` W.
  by move=> x hx; apply: hKW; right; apply: hK2.
have hI := @normal_top_mixed_identity R h2 d S hS phi chi r omega.
rewrite current_contraction_evaluation
  (normal_top_test_fix_right hOne hS2) in hI.
apply: (slice_real_total_almost_integral hLeb _ hI).
have hA := measure_almost_everywhere_and hLeb
  (normal_top_slice_contraction hS)
  (measure_almost_everywhere_and hLeb (normal_top_slice_fibre_null hS)
    (normal_top_slice_represented hS)).
apply: (measure_almost_everywhere_mono hLeb _ hA) => y [hC [hN hR]] /=.
case: (eqVneq (coef phi y) 0) => [->|hy]; first by rewrite !mul0r.
congr (_ * _).
rewrite -(hC (beta chi r)) current_contraction_evaluation.
rewrite (normal_top_test_fix_right hOne hS1).
apply/esym/normal_top_extension_value.
rewrite (normal_top_variation_represented hR).
rewrite (normal_top_density_represented hR).
have hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 (n + 1) 0 setT hU (Zy y) hR).
have hm := distribution_representation_measure hBase.
apply: (slice_real_total_almost_integral hm _
  (distribution_representation_action hBase (beta chi r))).
apply: (measure_null_subset hm _ (hN hR)) => x hx hpx; apply: hx.
have [hv _] := @normal_top_density_test_values R h2 d chi r x.
apply: congr1; apply: (etrans hv).
by rewrite hpx (hchi hy) mulr1.
Qed.

End NormalTopDensityEvaluation.
