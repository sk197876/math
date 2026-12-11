(** Federer (1969), 4.5.8, p. 482, with 4.3.2 (2), p. 438: for
    phi in D^n(R^n), n = d + 1, the cutoffs beta_r = b_r Y_{n+1}
    (f_phi o p) and g_r = b_r (f_phi o p)^2 of NormalTopDensityTests.v,
    and W_r = S restricted beta_r (a normal current with compact
    support), the second conclusion of 4.3.2 (2) with Phi = f_phi reads
      integral |f_phi(y)| M<W_r,p,y> dL^n y
        = M[(S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1}) restricted g_r],
    because W_r restricted p^# (f_phi ^ Omega) = W_r restricted p^# phi
    (NormalTopSliceFormula.v) equals the current on the right
    (NormalTopDensityContraction.v).  Supplied proof detail of the
    density formula "T = E^n restricted gamma" of 4.5.8. *)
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
  RealNormUP DistributionSubspaceTestValues PartialFunctionBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensityMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation DT m := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation hE m := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation inc m := (smooth_test_inclusion (hE m)).
Local Notation contract0 m beta T :=
  (@current_contraction R h2 (n + 1) 0 m setT hU (inc 0 beta) T).
Local Notation lnormal S :=
  (@is_locally_normal_current R h2 (n + 1) setT hU n S).
Local Notation p := (@normal_top_projection R n).
Local Notation hp := (@normal_top_projection_lipschitz R n).
Local Notation slice T hT y :=
  (@map_slice R h2 (n + 1) n 0 setT hU p hp T hT y).
Local Notation M0 := (@CurrentMass.value R h2 (n + 1) 0 setT hU).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation NAZ := (@current_form_comass R h2 n n).
Local Notation hNAZ := (@current_form_comass_real_norm R h2 n n).
Local Notation EZ := (@current_smooth_space R h2 n setT hV n).
Local Notation evZ := (@current_smooth_value R h2 n setT hV n).
Local Notation hEZ := (@current_smooth_space_laws R h2 n setT hV n).
Local Notation VT := (set_type (setT : set ZT)).
Local Notation dvaluesZ := (@distribution_domain_values R ZT setT
  (A_m Z R^o n) (DTZ n) (smooth_test_values_hom hEZ)).
Local Notation Kplus :=
  (positive_function_lattice (@compactly_supported_continuous_functions R VT)).
Local Notation beta phi r := (@normal_top_density_test R h2 d phi r).
Local Notation gw phi r := (@normal_top_density_weight R h2 d phi r).

Variables (S : C n) (hS : lnormal S).
Local Notation hL := (normal_top_locally_flat hS).

(** Source for [normal_top_density_coefficient_baire]: f_phi is a
    bounded continuous, hence bounded Baire, function on R^n, as needed
    for Phi = f_phi in 4.3.2 (1), (2), p. 438, applied in Federer 4.5.8,
    p. 482.  Supplied proof detail. *)
Lemma normal_top_density_coefficient_baire (phi : DTZ n) :
  @is_slice_bounded_baire_function R n (coef phi).
Proof.
split; first exact: (continuous_baire_function
  (@normal_top_coefficient_continuous R h2 n phi)).
have hField := @smooth_test_original_continuous_field R Z (A_m Z R^o n) NZ
  NAZ hNZ hNAZ setT EZ evZ hEZ phi.
have hKp : Kplus (fun v => NAZ (dvaluesZ phi v)).
  split; first exact: (@compact_continuous_vector_field_norm R VT
    (A_m Z R^o n) NAZ hNAZ (dvaluesZ phi) hField).
  by move=> v; exact: (real_seminorm_nonnegative hNAZ.1).
have [hs h0] := @normal_top_kplus_sup R n _ hKp.
exists (sup (range (fun v => NAZ (dvaluesZ phi v)))); split=> // y.
apply: le_trans (@normal_top_coefficient_bound R h2 n phi y) _.
by apply: ub_le_sup; [exact: hs.2 | exists (@normal_top_point R n y)].
Qed.

(** Source for [normal_top_density_mass]: "integral |Phi(y)| M<T,f,y>
    dL^n y = M[T restricted f^# (Phi ^ Omega)]", Federer 4.3.2 (2),
    p. 438, for T = S restricted beta_r (normal, with compact support,
    by 4.1.7, p. 358), f = p and Phi = f_phi, where T restricted
    p^# (f_phi ^ Omega) = (S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1})
    restricted g_r; used for the density formula of Federer 4.5.8,
    p. 482.  Supplied proof detail. *)
Lemma normal_top_density_mass (phi : DTZ n) r :
  is_measure_integral Leb (partial_function_total (fun y : ZT =>
    (`|coef phi y|%:E *
      M0 (slice (contract0 n (beta phi r) S) (hL (beta phi r)) y))%E))
    (M0 (contract0 0 (gw phi r) (normal_top_lower_current S))).
Proof.
have hW := locally_normal_compact_scalar_contraction (beta phi r) hS.
pose K := @Build_smooth_compact_set R X NX hNX setT
  (@current_support R h2 (n + 1) setT hU n (contract0 n (beta phi r) S))
  (fun x _ => I) hW.2.
have hNK : @normal_currents_supported_in R h2 (n + 1) setT hU n K
  (contract0 n (beta phi r) S) by split.
have hLip := @norm_open_local_lipschitz_compact R X (R_n R n) NX NZ hNX hNZ
  setT p (smooth_compact_carrier K) hU hp (smooth_compact_is_compact K)
  (smooth_compact_in_domain K).
have hFlat := map_slice_normal_flat hNK.
have hFin := @compact_represented_current_finite_mass R h2 (n + 1) n setT hU
  _ hNK.1.1.1 hNK.1.2.
have [hI _] := @federer_4_3_2_2_mass_integral R h2 (n + 1) n 0 setT hU p hp
  K _ (LipschitzConstant.laws hLip) _ hNK.1.1.1 hFlat hFin (hL (beta phi r))
  (coef phi) (normal_top_density_coefficient_baire phi).
have [phi' hphi] := @normal_top_full_test R h2 d phi.
rewrite (@normal_top_slice_form_contraction R h2 d _ (hL (beta phi r)) phi
  phi' hphi) in hI.
by rewrite (@normal_top_density_contraction R h2 d S phi phi' r hphi) in hI.
Qed.

End NormalTopDensityMass.
