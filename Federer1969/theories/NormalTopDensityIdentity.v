(** Federer (1969), 4.5.8, p. 482: "We also see from 4.3.2 (1) that,
    for phi in D^n(R^n), T(phi) = [S restricted p^# phi](Y_{n+1}) =
    int <e_1,...,e_n, phi(x)> <S,p,x>(Y_{n+1}) dL^n x".  The identity
    for the cutoffs, n = d + 1: 4.3.2 (1), p. 438, with
    T = S restricted beta_r, beta_r = b_r Y_{n+1} (f_chi o p), and
    Phi = f_phi gives, for every omega in D^0(R^{n+1}),
      int f_phi(y) <S restricted beta_r,p,y>(omega) dL^n y
        = [(S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1}) restricted g_r](omega)
    with g_r = b_r (f_chi o p) (f_phi o p) (NormalTopDensityMixed.v).
    Supplied proof detail (step P7 of PROGRESS.md, route (A)). *)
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
  SummableRealFunctionUP NormalTopDensityMass NormalTopDensityMixed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensityIdentity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation DT m := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation hE m := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation inc m := (smooth_test_inclusion (hE m)).
Local Notation contract0 m beta T :=
  (@current_contraction R h2 (n + 1) 0 m setT hU (inc 0 beta) T).
Local Notation actionX m := (@current_value R h2 (n + 1) setT hU m).
Local Notation lnormal S :=
  (@is_locally_normal_current R h2 (n + 1) setT hU n S).
Local Notation p := (@normal_top_projection R n).
Local Notation hp := (@normal_top_projection_lipschitz R n).
Local Notation slice T hT y :=
  (@map_slice R h2 (n + 1) n 0 setT hU p hp T hT y).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation beta phi r := (@normal_top_density_test R h2 d phi r).
Local Notation gm phi chi r := (@normal_top_mixed_weight R h2 d phi chi r).

Variables (S : C n) (hS : lnormal S).
Local Notation hL := (normal_top_locally_flat hS).

(** Source for [normal_top_mixed_identity]: 4.3.2 (1), p. 438, for
    T = S restricted beta_r (beta_r = b_r Y_{n+1} (f_chi o p)) and
    Phi = f_phi: int f_phi(y) <T,p,y>(omega) dL^n y =
    [T restricted p^# phi](omega) = (Q restricted g_r)(omega), where
    Q = S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1}, as in "T(phi) =
    [S restricted p^# phi](Y_{n+1})", Federer 4.5.8, p. 482.
    Supplied proof detail. *)
Lemma normal_top_mixed_identity (phi chi : DTZ n) r (omega : DT 0) :
  is_measure_integral Leb (real_total_integrand (fun y =>
    coef phi y * actionX 0 (slice (contract0 n (beta chi r) S)
      (hL (beta chi r)) y) omega))
    (actionX 0 (contract0 0 (gm phi chi r) (normal_top_lower_current S))
      omega)%:E.
Proof.
have [phi' hphi] := @normal_top_full_test R h2 d phi.
have h := @federer_4_3_2_1 R h2 (n + 1) n 0 setT hU p hp
  (contract0 n (beta chi r) S) (hL (beta chi r)) (coef phi) omega
  (@normal_top_density_coefficient_baire R h2 d phi).
rewrite (@normal_top_slice_form_contraction R h2 d _ (hL (beta chi r)) phi
  phi' hphi) in h.
by rewrite (@normal_top_mixed_contraction R h2 d phi chi S phi' r hphi) in h.
Qed.

End NormalTopDensityIdentity.
