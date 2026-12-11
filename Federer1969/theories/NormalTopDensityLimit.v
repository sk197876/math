(** Federer (1969), 4.5.8, pp. 481-482: the right side of the cutoff
    identity converges to T(phi).  With f_chi = 1 where f_phi <> 0,
    g_r = b_r (f_chi o p) (f_phi o p) = b_r (f_phi o p), and along
    r + 1 = 2^k the values Q(g_r) tend to
    int <Q->, f_phi o p> d||Q|| = T(phi) (bounded convergence, 2.4.9,
    as for "T(phi) = lim T_j(phi)", p. 481; normal_top_lower_limit).
    Supplied proof detail (step P7 of PROGRESS.md; the subsequence
    j = 2^k is F37's recorded divergence). *)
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
  NormalisedCurrentSealed NormalTopBoundaryLimit NormalTopCutoff
  NormalTopDensityEvaluation CurrentZeroCovectorMaps ExtendedRealOrderLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensityLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R (n + 1)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation CB := (@current_space R h2 n setT hV n).
Local Notation action := (@current_value R h2 n setT hV n).
Local Notation actionX m := (@current_value R h2 (n + 1) setT hU m).
Local Notation ed m := (@MultivectorDual.evaluation R X m).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation lnormal S :=
  (@is_locally_normal_current R h2 (n + 1) setT hU n S).
Local Notation p := (@normal_top_projection R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation Y := (@normal_top_height R n).
Local Notation gm phi chi r := (@normal_top_mixed_weight R h2 d phi chi r).

Variables (S : C n) (hS : lnormal S) (phi chi : DTZ n).
Hypothesis hRad : @normal_top_radon_hypotheses R h2 n S.
Hypothesis hchi : forall y, coef phi y != 0 -> coef chi y = 1.
Local Notation Q := (normal_top_lower_current S).

(** Source for [normal_top_density_right_limit]: Q(g_r) -> T(phi) as
    r + 1 = 2^k -> oo, where g_r = b_r (f_chi o p) (f_phi o p) and
    T(phi) = int <Q->, f_phi o p> d||Q||, in the proof of "T(phi) =
    [S restricted p^# phi](Y_{n+1})", Federer 4.5.8, pp. 481-482.
    Supplied proof detail. *)
Lemma normal_top_density_right_limit (T : CB) :
  is_measure_integral (normal_top_variation Q)
    (real_total_integrand (fun x : UT => ed 0 (normal_top_density Q x)
      (zf (coef phi (p (set_val x)))))) (action T phi)%:E ->
  extended_order_limit
    (fun k => (actionX 0 Q (gm phi chi (2 ^ k).-1))%:E) (action T phi)%:E.
Proof.
move=> hT.
apply: (@normal_top_lower_limit R h2 d S hS hRad T phi _
  (fun k x => normal_top_slab_cutoff (2 ^ k) (set_val x)) hT).
- move=> k x; rewrite normal_top_mixed_weight_values prednK ?expn_gt0 //.
  case: (eqVneq (coef phi (p (set_val x))) 0) => [->|hf].
    by rewrite !mulr0 linear0 scaler0.
  by rewrite (hchi hf) mul1r -linearZ.
- move=> k x; have /andP[h0 h1] := normal_top_cutoff_range (2 ^ k)
    (Y (set_val x)).
  by rewrite ger0_norm.
- move=> x; have [J hJ] := normal_top_cutoff_eventually (Y (set_val x)).
  exists J => k hk; apply: hJ.
  exact: leq_trans hk (ltnW (ltn_expl k (isT : (1 < 2)%N))).
Qed.

End NormalTopDensityLimit.
