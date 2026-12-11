(** Federer (1969), 4.5.8, p. 482: "We also see from 4.3.2 (1) that,
    for phi in D^n(R^n), T(phi) = [S restricted p^# phi](Y_{n+1}) =
    int <e_1,...,e_n, phi(x)> <S,p,x>(Y_{n+1}) dL^n x", for n = d + 1.
    The limit in y (step L2c of PROGRESS.md): dominated convergence
    (2.4.9, p. 85) in the identity of [normal_top_density_cutoff_identity]
    as k -> oo, with the inner limits of NormalTopDensityInner.v, the
    majorant of NormalTopDensityDomination.v and the right-side limit of
    NormalTopDensityLimit.v; then the endpoint [federer_4_5_8_density]. *)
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
  NormalisedCurrentSealed CurrentZeroCovectorMaps ExtendedRealOrderLimit
  NormalTopCutoff NormalTopDensityEvaluation NormalTopDensityLimit
  NormalTopDensityInner NormalTopDensityDomination NormalTopDensityCover
  NormalTopHeightIntegral NormalTopSliceHeightBound CurrentSliceFlatLength
  SummableRealNormed TotalScalarMeasurability MeasurableTotalLimits
  IncreasingScalarErrors MeasureStepIntegralIdentification
  RealSequenceLimitArithmetic ExtendedRealLimitBounds RealScalarOrderLimits
  ExtendedIncreasingLimitSupremum VectorDaniellPairingMeasurability
  TotalScalarLpUP MeasureIntegralBounds MeasurableFunctionUP.
Set Implicit Arguments.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensityOuter.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation CB := (@current_space R h2 n setT hV n).
Local Notation action := (@current_value R h2 n setT hV n).
Local Notation actionX m := (@current_value R h2 (n + 1) setT hU m).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation var m P hP :=
  (@NormalisedCurrent.measure R h2 (n + 1) m setT hU P hP).
Local Notation ed m := (@MultivectorDual.evaluation R (R_n R (n + 1)) m).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation lnormal S :=
  (@is_locally_normal_current R h2 (n + 1) setT hU n S).
Local Notation p := (@normal_top_projection R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation Y := (@normal_top_height R n).
Local Notation gm phi chi r := (@normal_top_mixed_weight R h2 d phi chi r).
Local Notation SN := (real_norm_metric_space (scalar_absolute_value_norm R)).

Variables (S : C n) (hS : lnormal S) (phi chi : DTZ n).
Hypothesis hRad : @normal_top_radon_hypotheses R h2 n S.
Hypothesis hchi : forall y, coef phi y != 0 -> coef chi y = 1.
Local Notation Q := (normal_top_lower_current S).
Local Notation hL := (normal_top_locally_flat hS).
Local Notation Zy y := (normal_top_slice hL y).
Local Notation bY r := (fun x : UT =>
  normal_top_slab_cutoff r.+1 (set_val x) * Y (set_val x)).
Local Notation E k y := (normal_top_extension (Zy y) (bY (2 ^ k).-1)).

(** Source for [normal_top_density_outer_limit]: if T(phi) =
    int <Q->, f_phi o p> d||Q||, then int f_phi(y) gamma(y) dL^n y =
    T(phi), by dominated convergence (Federer 2.4.9, p. 85) as k -> oo
    in int f_phi(y) <S,p,y>(b_(2^k) Y_{n+1}) dL^n y = Q(g_(2^k - 1))
    (4.3.2 (1), p. 438), whose right side tends to T(phi); this is
    "T(phi) = int <e_1,...,e_n, phi(x)> <S,p,x>(Y_{n+1}) dL^n x",
    4.5.8, p. 482.  Supplied proof detail. *)
Lemma normal_top_density_outer_limit (T : CB) :
  is_measure_integral (normal_top_variation Q)
    (real_total_integrand (fun x : UT => ed 0 (normal_top_density Q x)
      (zf (coef phi (p (set_val x)))))) (action T phi)%:E ->
  is_measure_integral Leb (real_total_integrand (fun y =>
    coef phi y * normal_top_slice_height hL y)) (action T phi)%:E.
Proof.
move=> hT.
have [H [[bH hHI] hHb]] :=
  @normal_top_density_majorant R h2 d S hS hRad phi chi hchi.
pose P y := (exists hR : rep 0 (Zy y), exists M : R, forall k,
    (measure_upper_integral (var 0 (Zy y) hR)
      (real_total_integrand (fun x : UT =>
        (normal_top_slab_cutoff (2 ^ k) (set_val x) *
          `|Y (set_val x)|)%R)) <= M%:E)%E) /\
  (forall hR : rep 0 (Zy y),
    var 0 (Zy y) hR [set x : UT | p (set_val x) <> y] = 0%E) /\
  (forall k, `|coef phi y * E k y| <= H y).
have hP : measure_almost_everywhere Leb [set y | P y].
  apply: (measure_almost_everywhere_mono hLeb _
    (measure_almost_everywhere_and hLeb
      (normal_top_slice_height_bounded hS hRad)
      (measure_almost_everywhere_and hLeb (normal_top_slice_fibre_null hS)
        hHb))) => y [hB [hN hb]].
  by split; last split.
pose F k y := if `[< P y >] then coef phi y * E k y else 0.
pose g y := if `[< P y >] then coef phi y * normal_top_slice_height hL y
  else 0.
pose H' y := if `[< P y >] then H y else 0.
have hconv y : extended_order_limit (fun k => (F k y)%:E) (g y)%:E.
  rewrite /F /g; case: asboolP => [[[hR [M hM]] [hN _]]|_];
    last exact: real_constant_order_limit.
  case: (eqVneq (coef phi y) 0) => [->|hc0].
    rewrite mul0r; have -> : (fun k => (0 * E k y)%:E) = fun _ => 0%:E.
      by apply: funext => k; rewrite mul0r.
    exact: real_constant_order_limit.
  have hl := @normal_top_slice_cutoff_limit R h2 d S hS chi y hR M hM (hN hR)
    (hchi hc0).
  exact: (real_scalar_order_limit (coef phi y) hl).
have hbd k y : `|F k y| <= H' y.
  rewrite /F /H'; case: asboolP => [[_ [_ hb]]|_]; first exact: hb.
  by rewrite normr0.
have hFI k : is_measure_integral Leb (real_total_integrand (F k))
    (actionX 0 Q (gm phi chi (2 ^ k).-1))%:E.
  have hE : measure_almost_everywhere Leb
      [set y | coef phi y * E k y = F k y].
    apply: (measure_almost_everywhere_mono hLeb _ hP) => y hy.
    by rewrite /F /= (@asboolT (P y) hy).
  exact: (slice_real_total_almost_integral hLeb hE
    (@normal_top_density_cutoff_identity R h2 d S hS phi chi hchi
      (2 ^ k).-1)).
have hH'I : is_measure_integral Leb (real_total_integrand H') bH%:E.
  apply: (slice_real_total_almost_integral hLeb _ hHI).
  apply: (measure_almost_everywhere_mono hLeb _ hP) => y hy.
  by rewrite /H' /= (@asboolT (P y) hy).
have hFm k : is_measure_measurable_function Leb
    (partial_function_total (F k : Z -> SN)).
  exact: (real_integrand_measurable_scalar_norm hLeb (hFI k).1).
have hgm0 := @measurable_total_functions_almost_limit R _ SN Leb hLeb F g
  setT hFm (measure_almost_everywhere_true hLeb)
  (fun y _ => real_order_limit_scalar_norm_sequence (hconv y)).
have hgm : is_measure_measurable_function Leb (real_total_integrand g).
  exact: (measurable_partial_real_embedding hLeb
    (total_scalar_real_measurable hLeb hgm0)).
have hgb y : `|g y| <= H' y.
  rewrite -lee_fin; apply: (extended_order_limit_upper_bound
    (real_sequence_limit_absolute (hconv y))) => k.
  by rewrite lee_fin; exact: hbd.
have [b [hgI _]] := real_total_dominated_integral hLeb hgm hH'I hgb.
have hlim := real_pointwise_dominated_known_integral_limit hLeb
  (ex_intro _ bH hH'I) hFI hgI hbd hconv.
have hRl := @normal_top_density_right_limit R h2 d S hS phi chi hRad hchi
  T hT.
have hb : b = action T phi.
  by apply: EFin_inj; exact: (extended_order_limit_unique hlim hRl).
rewrite -hb; apply: (slice_real_total_almost_integral hLeb _ hgI).
apply: (measure_almost_everywhere_mono hLeb _ hP) => y hy.
by rewrite /g /= (@asboolT (P y) hy).
Qed.

End NormalTopDensityOuter.
