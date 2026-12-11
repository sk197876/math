(** Federer (1969), 4.5.8, pp. 481-482: the value
    gamma(y) = <S,p,y>(Y_{n+1}).  For a 0-current P representable by
    integration such that the integrals ||P||(b_(2^k)(Y_{n+1})
    |Y_{n+1}|) are bounded in k, the function |Y_{n+1}| is ||P||
    summable (monotone convergence, 2.4.7, p. 84) and so is
    <P->, Y_{n+1}>; for L^n almost all y this applies to P = <S,p,y>
    (NormalTopSliceHeightBound.v).  Supplied proof detail of
    "gamma(x) = <S,p,x>(Y_{n+1})" (step P6'-d3 of PROGRESS.md). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws RealMetricBackground InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates AlternatingForms ExteriorGrading RealFunctionalNormUP
  ContinuousDualUP CurrentCoefficientNorms CurrentCoefficientCompleteness
  CurrentMultivectorDual MultivectorDualUP MultivectorDualSealed
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP WeakEvaluationTopologyUP
  WeakEvaluationMeasurableCoordinates VectorDaniellRationalSpan
  MeasurableVariableDualPairing RealTotalMeasurabilityProjection
  CurrentZeroCovectorMaps CompactScalarVectorIdentification
  NormBoundedLinearTopology NormFiniteLinearBound MeasureUP
  MeasureFiniteClosure RadonMeasureUP PartialFunctionUP MeasureAlmostBasic
  PartialFunctionBasic PartialFunctionPreimages MeasurableFunctionUP
  ExtendedRealOrderTopology MeasureIntegralUP SummableRealFunctionUP
  SlicePropertiesFlatSummable VectorDaniellPairingMeasurability
  ContinuousRealIntegrandMeasurable RadonBorelRegularity
  MeasureIncreasingConvergence TotalExtendedLowerLimit ExtendedLowerLimit
  ExtendedLowerLimitUP ExtendedLowerLimitUpperBound
  StieltjesContinuityPoints SummableIncreasingLimits
  MeasureNonnegativeLowerIntegral MeasureIntegralUniqueness
  MeasureIntegralBounds NormClassZeroTopology NormRegularity ScalarSignBorel
  NormalTopCutoff NormalTopSlab NormalTopSlabForm NormalTopStatement
  NormalTopFunctional
  NormalTopSliceBasic NormalTopIntegrable MeasureNonnegativeIntegral
  MeasureAlmostUP PartialExtendedOrderLoci ExtendedRealOrderLimit
  NormalTopDensityUpper NormalCurrentsUP FlatCurrentsUP
  EuclideanLebesgueDimensions MapSliceLocalFlat NormalTopSliceHeightBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopHeightIntegral.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation SA := (real_norm_metric_space hNA).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation ed m := (@MultivectorDual.evaluation R X m).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation Y := (@normal_top_height R n).
Local Notation Yf := (@normal_top_height_function R n).

(** Source for [normal_top_height_line_continuous]: the coordinate
    function Y_{n+1} is continuous on R^{n+1}, Federer 4.5.8, p. 481
    (Y_{n+1} is linear, 1.1.2).  Supporting lemma. *)
Lemma normal_top_height_line_continuous :
  continuous (fun x : UT => (Y (set_val x) : real_line_metric R)).
Proof.
have hl := @norm_bounded_linear_continuous R X R^o NX (fun t : R^o => `|t|)
  hNX hNA Y (@normal_top_height_bounded R n).
have hY : continuous (fun x : UT => (Y (set_val x) : SA)).
  move=> x; apply: continuous_comp; last exact: hl.
  exact: initial_continuous.
move=> x.
exact: (continuous_comp (hY x) (@scalar_norm_real_identity_continuous R _)).
Qed.

(** Source for [normal_top_height_cutoff_continuous]: the functions
    b_j(Y_{n+1}) |Y_{n+1}| on R^{n+1} are continuous, Federer 4.5.8,
    p. 481 (beta_j in D^0(R), Y_{n+1} linear).  Supporting lemma. *)
Lemma normal_top_height_cutoff_continuous j :
  continuous (fun x : UT => (normal_top_slab_cutoff j (set_val x) *
    `|Y (set_val x)| : real_line_metric R)).
Proof.
have hY : continuous (fun x : UT => (Y (set_val x) : SA)).
  have hl := @norm_bounded_linear_continuous R X R^o NX (fun t : R^o => `|t|)
    hNX hNA Y (@normal_top_height_bounded R n).
  move=> x; apply: continuous_comp; last exact: hl.
  exact: initial_continuous.
have hb := norm_class_continuous (@normal_top_cutoff_class R j 0).
have hc : continuous (fun x : UT =>
    (normal_top_cutoff j (Y (set_val x)) : real_line_metric R)).
  move=> x.
  have h1 := continuous_comp (hY x) (@norm_class_zero_continuous_at R R^o R^o
    _ _ hNA hNA _ _ _ hb I).
  exact: (continuous_comp h1 (@scalar_norm_real_identity_continuous R _)).
move=> x; apply: (cvgM (hc x)).
apply: (@cvg_norm _ R^o); exact: normal_top_height_line_continuous.
Qed.

Local Notation NY0 := (@current_form_comass R h2 (n + 1) 0).
Local Notation hNY0 := (@current_form_comass_real_norm R h2 (n + 1) 0).
Local Notation hDual0 :=
  (@current_multivector_continuous_dual R h2 (n + 1) 0).
Local Notation DN0 := (@current_vector_mass R h2 (n + 1) 0).

Variables (P : C 0) (hP : rep 0 P) (M : R).
Local Notation rho :=
  (@NormalisedCurrent.measure R h2 (n + 1) 0 setT hU P hP).
Local Notation xi :=
  (@NormalisedCurrent.auxiliary_density R h2 (n + 1) 0 setT hU P hP).
Local Notation hL := (@NormalisedCurrent.laws R h2 (n + 1) 0 setT hU P hP).
Hypothesis hM : forall k, (measure_upper_integral rho
  (real_total_integrand (fun x : UT =>
    (normal_top_slab_cutoff (2 ^ k) (set_val x) * `|Y (set_val x)|)%R))
  <= M%:E)%E.

(** Source for [normal_top_height_abs_integral]: if the integrals
    ||P||(b_(2^k)(Y_{n+1}) |Y_{n+1}|) are at most M, then |Y_{n+1}| is
    ||P|| summable, by monotone convergence (Federer 2.4.7, p. 84),
    since b_(2^k)(Y_{n+1}(x)) = 1 for all large k (4.5.8, p. 481).
    Supporting lemma for "gamma(x) = <S,p,x>(Y_{n+1})", 4.5.8,
    p. 482. *)
Lemma normal_top_height_abs_integral : exists a : R,
  is_measure_integral rho
    (real_total_integrand (fun x : UT => `|Y (set_val x)|)) a%:E.
Proof.
have hBase := normalised_distribution_representation_laws hL.
have hm := distribution_representation_measure hBase.
have hbr := radon_borel_regular hm (distribution_representation_radon hBase).
pose F k (x : UT) : extended_real_line R :=
  (normal_top_slab_cutoff (2 ^ k) (set_val x) *
  `|Y (set_val x)|)%:E.
have hfm k : is_measure_measurable_function rho (partial_function_total
    (F k)).
  rewrite /F -slice_real_total_integrandE.
  exact: (continuous_real_integrand_measurable hm hbr
    (@normal_top_height_cutoff_continuous (2 ^ k)%N)).
have hnn k : measure_almost_everywhere rho
    (partial_extended_nonnegative_locus (partial_function_total (F k))).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm)) => x _.
  exists (F k x); split=> //.
  have /andP[hb _] := normal_top_cutoff_range (2 ^ k) (Y (set_val x)).
  by rewrite lee_fin mulr_ge0.
have hmon k : measure_almost_everywhere rho (partial_extended_le_locus
    (partial_function_total (F k)) (partial_function_total (F k.+1))).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm)) => x _.
  exists (F k x), (F k.+1 x); split=> //; split=> //.
  rewrite lee_fin; apply: ler_wpM2r; first exact: normr_ge0.
  exact: normal_top_cutoff_doubling.
have [_ [hgI hlim]] := measure_increasing_convergence hm
  (total_extended_lower_limit_specification F) hfm hnn hmon.
have hF : total_extended_lower_limit F = fun x => `|Y (set_val x)|%:E.
  apply: funext => x.
  have [J hJ] := normal_top_cutoff_eventually (Y (set_val x)).
  have hN k : (J <= k)%N -> F k x = `|Y (set_val x)|%:E.
    move=> hk; rewrite /F /normal_top_slab_cutoff hJ ?mul1r //.
    exact: leq_trans hk (ltnW (ltn_expl k (isT : (1 < 2)%N))).
  apply/eqP; rewrite eq_le; apply/andP; split.
    apply: (extended_lower_limit_eventual_upper_bound
      (extended_lower_limit_laws _)).
    by exists J => k hk; rewrite hN.
  apply: (extended_lower_limit_eventual_bound (extended_lower_limit_laws _)).
  by exists J => k hk; rewrite hN.
rewrite hF in hgI hlim.
set L := measure_lower_integral rho _ in hgI hlim.
have hLM : (L <= M%:E)%E.
  apply: (extended_increases_to_le_bound hlim) => k.
  have [hI _] := nonnegative_measurable_function_integral hm (hfm k) (hnn k).
  rewrite -(measure_upper_integral_unique
    (measure_upper_integral_specification _ _) hI.2.1).
  by have := hM k; rewrite slice_real_total_integrandE.
have hL0 : (0 <= L)%E.
  apply: (measure_lower_integral_nonnegative hm).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm)) => x _.
  by exists `|Y (set_val x)|%:E; split=> //; rewrite lee_fin.
have hLf : L \is a fin_num.
  by rewrite ge0_fin_numE // (le_lt_trans hLM (ltry _)).
by exists (fine L); rewrite slice_real_total_integrandE fineK.
Qed.

(** Source for [normal_top_height_pairing_integral]: if the integrals
    ||P||(b_(2^k)(Y_{n+1}) |Y_{n+1}|) are bounded, then <P->, Y_{n+1}>
    is ||P|| summable (dominated by |Y_{n+1}|, Federer 2.4.11, p. 87)
    and its integral is the 4.1.5 extension P(Y_{n+1}), p. 349; with
    P = <S,p,y> this is "gamma(x) = <S,p,x>(Y_{n+1})", 4.5.8, p. 482.
    Supplied proof detail. *)
Lemma normal_top_height_pairing_integral :
  is_measure_integral (normal_top_variation P)
    (real_total_integrand (fun x => ed 0 (normal_top_density P x)
      (zf (Yf x))))
    (normal_top_extension P Yf)%:E.
Proof.
have hBase := normalised_distribution_representation_laws hL.
have hm := distribution_representation_measure hBase.
have hr := distribution_representation_radon hBase.
have [a ha] := normal_top_height_abs_integral.
have hW := distribution_representation_weak_measurable hBase.
have hXi := @weak_evaluation_measurable_coordinates _ _ _ _ _ _ _ _ hm _ hW.
have hDN := real_total_measurability_projection hm
  (normalised_distribution_density_norm_measurable hL).
have [F hF] := rational_dense_subspace_exists
  (@current_form_separable R h2 (n + 1) 0).
pose k x : Hom (A_m X R^o 0) R^o := ed 0 (xi x).
have hk x y : `|k x y| <= DN0 (xi x) * NY0 y.
  exact: (real_functional_norm_bound (continuous_dual_norm_laws hDual0 (xi x))
    y).
have hC x : 0 <= DN0 (xi x).
  exact: (real_functional_norm_nonnegative
    (continuous_dual_norm_laws hDual0 (xi x))).
have hZero : continuous
    (fun c : real_line_metric R => (zf c : real_norm_metric_space hNY0)).
  have hBound := @norm_bounded_linear_continuous R R^o (A_m X R^o 0)
    (fun c : R^o => `|c|) NY0 hNA hNY0 zf
    (@current_scalar_zero_form_bounded R h2 (n + 1)).
  move=> c; exact: (continuous_comp
    (@real_scalar_norm_identity_continuous R c) (hBound c)).
pose eta (x : UT) := zf (Yf x).
have hEtaC : continuous (eta : UT -> real_norm_metric_space hNY0).
  move=> x; have h3 := @normal_top_height_line_continuous x.
  exact: (continuous_comp h3 (hZero _)).
have hEta : is_measure_measurable_function rho
    (partial_function_total (eta : UT -> real_norm_metric_space hNY0)).
  constructor.
  - rewrite partial_function_total_domain.
    exact: measure_almost_everywhere_true hm.
  - move=> V hV; rewrite partial_function_total_preimage.
    exact: (radon_open_measurable hr ((continuousP _).1 hEtaC V hV)).
have hFm := @measurable_variable_dual_pairing R UT (A_m X R^o 0) NY0 hNY0 F
  hF rho hm k (fun x => DN0 (xi x)) hC hk hDN eta (fun y _ => hXi y) hEta.
have hbound x : `|ed 0 (xi x) (eta x)| <= `|Y (set_val x)|.
  apply: le_trans (hk x (eta x)) _.
  rewrite /eta current_zero_form_coefficient_norm.
  rewrite current_scalar_zero_form_inverse.
  have h1 := normalised_distribution_density_unit_bound hL x.
  by apply: le_trans (ler_wpM2r (normr_ge0 _) h1) _; rewrite mul1r.
have [c [hc _]] := real_total_dominated_integral hm hFm ha hbound.
have hc' : is_measure_integral (normal_top_variation P)
    (real_total_integrand (fun x => ed 0 (normal_top_density P x)
      (zf (Yf x)))) c%:E.
  by rewrite (normal_top_variation_represented hP)
    (normal_top_density_represented hP).
by rewrite (normal_top_extension_value hc').
Qed.

End NormalTopHeightIntegral.

Section NormalTopSliceHeightIntegral.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R (n + 1)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation ed m := (@MultivectorDual.evaluation R X m).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation lnormal S :=
  (@is_locally_normal_current R h2 (n + 1) setT hU n S).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation Yf := (@normal_top_height_function R n).

Variables (S : C n) (hS : lnormal S).
Hypothesis hRad : @normal_top_radon_hypotheses R h2 n S.
Local Notation hL := (normal_top_locally_flat hS).
Local Notation Zy y := (normal_top_slice hL y).

(** Source for [normal_top_slice_height_integral]: for L^n almost all
    y, <S,p,y> is representable by integration and
    gamma(y) = <S,p,y>(Y_{n+1}) = int <<S,p,y>->, Y_{n+1}> d||<S,p,y>||,
    the integral existing, in the proof of Federer 4.5.8, p. 482
    (4.1.5, p. 349; 4.3.2 (2), p. 438).  Supplied proof detail. *)
Lemma normal_top_slice_height_integral :
  measure_almost_everywhere Leb [set y | rep 0 (Zy y) /\
    is_measure_integral (normal_top_variation (Zy y))
      (real_total_integrand (fun x => ed 0 (normal_top_density (Zy y) x)
        (zf (Yf x))))
      (normal_top_slice_height hL y)%:E].
Proof.
apply: (measure_almost_everywhere_mono hLeb _
  (normal_top_slice_height_bounded hS hRad)) => y [hR [M hM]].
by split=> //; exact: (normal_top_height_pairing_integral hM).
Qed.

End NormalTopSliceHeightIntegral.
