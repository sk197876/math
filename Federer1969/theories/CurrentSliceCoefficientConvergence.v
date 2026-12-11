(** Federer (1969), 4.2.1, p. 395: uniform convergence of
    coefficients gives weak convergence of their contractions.
    A finite total variation turns the uniform error into an L1
    error; the original measurable-contraction bound then gives
    mass convergence. The scalar zero-form adapter combines the
    limits for a normal current and its normal boundary. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  CurrentDomain CurrentCoefficientNorms CurrentCoefficientCompleteness CurrentSpaces
  CurrentPointEvaluation CurrentBoundary CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentContraction DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CurrentMeasurableMultiplierUP CurrentMeasurableProducts
  CurrentMeasurableContractionLoneBound CurrentMeasurableSmoothAgreement
  CurrentMassSealed CurrentMassBasic CurrentMassRepresentation CurrentMassWeakConvergence
  CurrentWeakSequenceLimit CurrentWeakLimitOperations NormalCurrentsUP NormalCurrentBoundary
  CompactRepresentedCurrentMass MeasureUP MeasureIntegralUP MeasureLpNorm MeasureLpConvergence
  CompactRepresentedCurrentMass MeasureUP MeasureIntegralUP MeasureLpNorm MeasureLpConvergence
  SummableRealFunctionUP VectorDaniellRationalSpan PartialFunctionUP PartialFunctionBasic
  PartialNormedArithmetic MeasurableFunctionUP MeasurableNormedFunctionUP
  MeasurableNormedDifference SeparableVectorLone FiniteMeasureLoneUniformBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section UniformCoefficientConvergence.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variables n k p : nat.
Local Notation X := (R_n R n).
Local Notation Y := (A_m X R^o k).
Local Notation NY := (@current_form_comass R h2 n k).
Local Notation hNY := (@current_form_comass_real_norm R h2 n k).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU (k+p)).
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n (k+p) U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n (k+p) U hU T hT).
Local Notation hm := (distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n (k+p) U hU T hT))).

(** Source for [current_measurable_contraction_uniform_weak_limit]:
    eventural uniform coefficient errors bounded by each positive delta
    give weak convergence of the actual measurable contractions. The
    finite total variation is written as an ordinary real mass. *)
Theorem current_measurable_contraction_uniform_weak_limit
    (mass : R) (f : UT -> Y) (v : nat -> UT -> Y)
    (hf : is_locally_summable_current_field hNY mu f)
    (hv : forall i, is_locally_summable_current_field hNY mu (v i)) :
  mu setT = mass%:E ->
  (forall delta, 0 < delta -> exists K, forall i, (K <= i)%N ->
    forall x, NY (f x - v i x) < delta) ->
  @is_current_weak_sequence_limit R h2 n p U hU
    (fun i => @current_measurable_contraction R h2 n k p U hU T hT (v i) (hv i))
    (@current_measurable_contraction R h2 n k p U hU T hT f hf).
Proof.
move=> hTotal hUniform.
have hMassNonnegative : 0 <= mass.
  have h := measure_nonnegative hm setT.
  by rewrite hTotal lee_fin in h.
pose total := fun w : UT -> Y => partial_function_total
  (fun x : UT => (w x : real_norm_metric_space hNY)).
have [Dset hDset] := rational_dense_subspace_exists
  (@current_form_separable R h2 n k).
have hNormed (w : UT -> Y) (hw : is_locally_summable_current_field hNY mu w) :
    is_measurable_normed_function mu (total w).
  exact: (@measurable_separable_vector_total R UT Y NY hNY Dset hDset mu hm
    (fun x : UT => (w x : real_norm_metric_space hNY)) hw.1).
have [D [hD hMassBound]] := @current_measurable_contraction_lone_bound
  R h2 n k p U hU T hT.
apply: (@current_mass_convergence_is_weak R h2 n p U hU
  (fun i => @current_measurable_contraction R h2 n k p U hU T hT (v i) (hv i))
  (@current_measurable_contraction R h2 n k p U hU T hT f hf)) => epsilon hEpsilon.
pose den := (D+1) * (mass+1).
have hDpositive : 0 < D+1 by lra.
have hMassPositive : 0 < mass+1 by lra.
have hDen : 0 < den by rewrite /den; exact: mulr_gt0.
pose delta := epsilon / den.
have hDelta : 0 < delta by rewrite /delta; exact: divr_gt0.
have [K hK] := hUniform delta hDelta.
exists K => i hKi.
have hMDiff := @measurable_normed_function_subtract R UT Y NY hNY mu hm
  (total f) (total (v i)) (hNormed f hf) (hNormed (v i) (hv i)).
have hPositive : (0 <= measure_lp_distance mu NY 1 (total f) (total (v i)))%E.
  exact: (@measure_lp_norm_nonnegative R UT Y NY hNY mu 1%R
    (partial_vector_subtract (total f) (total (v i))) hm (lexx _) hMDiff.1).
have hPoint x : NY (f x - v i x) <= delta.
  exact: ltW (hK i hKi x).
have hSmall := @finite_measure_lone_uniform_bound R UT Y NY hNY mu hm mass delta
  (fun x : UT => (f x : real_norm_metric_space hNY))
  (fun x : UT => (v i x : real_norm_metric_space hNY)) hTotal
  (hNormed f hf) (hNormed (v i) (hv i)) hPoint.
have hDistanceIntegral := @total_vector_lone_distance_integral R UT Y NY hNY mu hm
  (fun x : UT => (f x : real_norm_metric_space hNY))
  (fun x : UT => (v i x : real_norm_metric_space hNY))
  (hNormed f hf) (hNormed (v i) (hv i)).
have hFiniteDistance : (measure_lp_distance mu NY 1 (total f) (total (v i)) < +oo)%E.
  exact: le_lt_trans hSmall (ltry _).
have hNumber : measure_lp_distance mu NY 1 (total f) (total (v i)) \is a fin_num.
  rewrite (ge0_fin_numE hPositive).
  exact: hFiniteDistance.
pose a := fine (measure_lp_distance mu NY 1 (total f) (total (v i))).
have hDistanceValue : measure_lp_distance mu NY 1 (total f) (total (v i)) = a%:E.
  by rewrite /a fineK.
have hA : is_measure_integral mu
    (real_total_integrand (fun x => NY (f x - v i x))) a%:E.
  rewrite -hDistanceValue.
  exact: hDistanceIntegral.
have hAUpper : a <= delta * mass.
  have h := hSmall.
  by rewrite hDistanceValue lee_fin in h.
have hError := hMassBound f (v i) hf (hv i) a hA.
have hDeltaValue : delta * den = epsilon.
  by rewrite /delta divfK // gt_eqF.
have hDeltaNonnegative : 0 <= delta by exact: ltW hDelta.
rewrite /den in hDeltaValue.
have hRemainder : 0 < delta * (D + mass + 1).
  apply: mulr_gt0 hDelta _.
  have hPositiveSum : 0 < (D + 1) + mass.
    have h := ltr_leD hDpositive hMassNonnegative.
    by rewrite add0r in h.
  by rewrite addrAC.
have hExpand : D * (delta * mass) + delta * (D + mass + 1) =
    delta * ((D+1) * (mass+1)) by ring.
have hProduct : D * (delta * mass) < epsilon.
  have hEpsilonIdentity : D * (delta * mass) + delta * (D + mass + 1) = epsilon.
    by rewrite hExpand hDeltaValue.
  rewrite -hEpsilonIdentity ltrDl.
  exact: hRemainder.
have hReal : D * a < epsilon.
  exact: le_lt_trans (ler_wpM2l hD hAUpper) hProduct.
apply: le_lt_trans hError _.
by rewrite lte_fin; exact: hReal.
Qed.
End UniformCoefficientConvergence.

Section NormalZeroFormBoundaryConvergence.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (A_m X R^o 0%N).
Local Notation NY := (@current_form_comass R h2 n 0%N).
Local Notation hNY := (@current_form_comass_real_norm R h2 n 0%N).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n U).
Local Notation C := (fun d => @current_space R h2 n U hU d).
Local Notation E := (@current_smooth_space R h2 n U hU 0%N).
Local Notation ev := (@current_smooth_value R h2 n U hU 0%N).
Variable T : C m.+1.
Hypothesis hNormal : @is_normal_current R h2 n U hU m.+1 T.
Local Notation bd := (@current_boundary R h2 n m U hU T).
Local Notation hBoundaryNormal := (@normal_current_boundary R h2 n U hU m T hNormal).
Local Notation hT := hNormal.1.1.
Local Notation hB := hBoundaryNormal.1.1.
Local Notation muT := (@NormalisedCurrent.measure R h2 n m.+1 U hU T hT).
Local Notation muB := (@NormalisedCurrent.measure R h2 n m U hU bd hB).
Variable f : UT -> Y.
Hypothesis hfT : is_locally_summable_current_field hNY muT f.
Hypothesis hfB : is_locally_summable_current_field hNY muB f.
Variable g : nat -> E.
Local Notation coefficient := (fun i => fun x : UT => ev (g i) (set_val x)).
Local Notation hgT := (fun i => @current_smooth_form_variation_summable
  R h2 n 0%N m.+1 U hU T hT (g i)).
Local Notation hgB := (fun i => @current_smooth_form_variation_summable
  R h2 n 0%N m U hU bd hB (g i)).

(** Source for [current_normal_zero_form_boundary_difference_weak_limit]:
    smooth zero-form coefficients converging uniformly on the original
    current domain give weak convergence of (dT) contracted g_i minus
    d(T contracted g_i). The target need only be locally summable on
    both actual variation measures; no compact support is imposed on
    any coefficient. *)
Theorem current_normal_zero_form_boundary_difference_weak_limit :
  (forall delta, 0 < delta -> exists K, forall i, (K <= i)%N ->
    forall x : UT, NY (f x - coefficient i x) < delta) ->
  @is_current_weak_sequence_limit R h2 n m U hU
    (fun i => @current_contraction R h2 n 0%N m U hU (g i) bd -
      @current_boundary R h2 n m U hU
        (@current_contraction R h2 n 0%N m.+1 U hU (g i) T))
    (@current_measurable_contraction R h2 n 0%N m U hU bd hB f hfB -
      @current_boundary R h2 n m U hU
        (@current_measurable_contraction R h2 n 0%N m.+1 U hU T hT f hfT)).
Proof.
move=> hUniform.
have hFiniteT := @compact_represented_current_finite_mass
  R h2 n m.+1 U hU T hT hNormal.2.
have [massT [hMassTNonnegative hMassT]] :=
  @current_finite_mass_value R h2 n m.+1 U hU T hFiniteT.
have hTotalT : muT setT = massT%:E.
  by rewrite -(@current_represented_mass_total R h2 n m.+1 U hU T hT) hMassT.
have hFiniteB := @compact_represented_current_finite_mass
  R h2 n m U hU bd hB hBoundaryNormal.2.
have [massB [hMassBNonnegative hMassB]] :=
  @current_finite_mass_value R h2 n m U hU bd hFiniteB.
have hTotalB : muB setT = massB%:E.
  by rewrite -(@current_represented_mass_total R h2 n m U hU bd hB) hMassB.
have hWeakT := @current_measurable_contraction_uniform_weak_limit
  R h2 n 0%N m.+1 U hU T hT massT f (fun i => coefficient i)
  hfT hgT hTotalT hUniform.
have hWeakB := @current_measurable_contraction_uniform_weak_limit
  R h2 n 0%N m U hU bd hB massB f (fun i => coefficient i)
  hfB hgB hTotalB hUniform.
have hWeakBoundary := @current_weak_limit_boundary R h2 n m U hU
  (fun i => @current_measurable_contraction R h2 n 0%N m.+1 U hU T hT
    (coefficient i) (hgT i))
  (@current_measurable_contraction R h2 n 0%N m.+1 U hU T hT f hfT) hWeakT.
have hSmoothB (i : nat) := @current_measurable_contraction_smooth_agreement
  R h2 n 0%N m U hU bd hB (g i).
have hSmoothT (i : nat) := @current_measurable_contraction_smooth_agreement
  R h2 n 0%N m.+1 U hU T hT (g i).
move=> psi epsilon hEpsilon.
have hHalf : 0 < epsilon/2 by lra.
have [K hK] := hWeakB psi (epsilon/2) hHalf.
have [J hJ] := hWeakBoundary psi (epsilon/2) hHalf.
exists (maxn K J) => i hNi.
have hBError := hK i (leq_trans (leq_maxl K J) hNi).
have hTError := hJ i (leq_trans (leq_maxr K J) hNi).
pose b := fun i => @current_measurable_contraction R h2 n 0%N m U hU bd hB
  (coefficient i) (hgB i).
pose c := fun i => @current_measurable_contraction R h2 n 0%N m.+1 U hU T hT
  (coefficient i) (hgT i).
pose b0 := @current_measurable_contraction R h2 n 0%N m U hU bd hB f hfB.
pose c0 := @current_measurable_contraction R h2 n 0%N m.+1 U hU T hT f hfT.
rewrite -(hSmoothB i) -(hSmoothT i).
pose Eeval := @current_point_evaluation R h2 n m U hU psi.
change (`|Eeval (b i - @current_boundary R h2 n m U hU (c i)) -
  Eeval (b0 - @current_boundary R h2 n m U hU c0)| < epsilon).
have hDifference : Eeval (b i - @current_boundary R h2 n m U hU (c i)) -
    Eeval (b0 - @current_boundary R h2 n m U hU c0) =
    (@current_value R h2 n U hU m (b i) psi -
      @current_value R h2 n U hU m b0 psi) -
    (@current_value R h2 n U hU m (@current_boundary R h2 n m U hU (c i)) psi -
      @current_value R h2 n U hU m (@current_boundary R h2 n m U hU c0) psi).
  rewrite !(linearB (hom_as_linear Eeval)); ring.
rewrite hDifference.
apply: le_lt_trans (ler_normD _ _) _.
rewrite normrN.
have hSum := ltrD hBError hTError.
by rewrite -splitr in hSum.
Qed.
End NormalZeroFormBoundaryConvergence.
