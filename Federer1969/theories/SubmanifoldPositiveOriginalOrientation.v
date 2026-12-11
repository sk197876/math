(** Federer (1969), 4.1.31, p. 390:
    the ACTUAL normalized orientation of
    a positive multiple of the oriented
    Hausdorff current is defined at every
    point of its finite local carrier.
    This is applied only after localizing
    the original component to a precompact chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  MetricSubsetBackground InnerNorm InnerMetric InnerOwnNormTopology
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion CurrentOrientationSealed
  DistributionIntegrationRepresentationUP
  CurrentScaledIntegrationRepresentation CurrentPositiveContinuousOrientation
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationCurrentRepresentation SubmanifoldHausdorffOpenMass
  HausdorffMeasure HausdorffClosedCoverAgreement OpenSubspaceMeasure
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MetricClosedBalls PartialFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PositiveManifoldOrientation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (metric_subset (U : set XT)).
Variable Q : set X.
Hypothesis hQU : Q `<=` U.
Hypothesis hQ : @is_euclidean_submanifold R n m 1 Q.
Local Notation QT := (metric_subset (Q : set XT)).
Local Notation H := (@hausdorff_measure R XT m).
Hypothesis hFinite : (H Q < +oo)%E.
Variable eta : QT -> VT.
Hypothesis hEta : @is_submanifold_orienting_field R h2 n m Q eta.
Variable P : @current_space R h2 n U hU m.
Hypothesis hP : @is_submanifold_orientation_current R h2 n m U hU Q eta P.
Variable c : R.
Hypothesis hC : 0 < c.
Variable T : @current_space R h2 n U hU m.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Hypothesis hEqual : T = c*:P.
Local Notation gamma := (@open_subspace_measure R XT U (measure_restrict H Q)).

(** Source for [submanifold_positive_original_orientation_at_point]:
    the original quotient field equals
    the continuous unit field at every
    local manifold point, not only
    almost everywhere, by 4.1.7 and
    the postscript of 4.1.31, p. 390.
    The finite carrier is an internal
    coordinate patch in the final application. *)
Theorem submanifold_positive_original_orientation_at_point
    (b : QT) (bU : UT) (hSame : set_val b = set_val bU) :
  partial_function_graph (@CurrentOrientation.value R h2 n m U hU T hT)
    bU (eta b).
Proof.
have hH := @hausdorff_measure_is_measure R XT m.
have hCompactFinite : forall K : set XT, compact K -> K `<=` U ->
    (H (Q `&` K) < +oo)%E.
  move=> K _ _; apply: (le_lt_trans _ hFinite).
  apply: (measure_mono hH); by move=> x hx; exact hx.1.
have [g [hOn [hOff [hBound [hField hRepP]]]]] :=
  @submanifold_orientation_current_representation R h2 n m U hU Q eta
    hQU hQ hCompactFinite hEta P hP.
have hGamma := distribution_representation_measure hRepP.
have hRep : @is_current_integration_representation R h2 n m U hU T gamma
    (fun z : UT => c*:g (set_val z)).
  rewrite hEqual.
  exact: (@current_nonzero_scaled_integration_representation R h2 n m U hU
    gamma (fun z : UT => g (set_val z)) P c (lt0r_neq0 hC) hRepP).
have hCarried : measure_almost_everywhere gamma [set z : UT | Q (set_val z)].
  rewrite /measure_almost_everywhere /gamma /open_subspace_measure /measure_restrict.
  have hEmpty : Q `&` (set_val @` (~` [set z : UT | Q (set_val z)])) = set0.
    apply/seteqP; split; last by move=> x [].
    move=> x [hQx [z hNot hVal]].
    have hzQ : Q (set_val z) by rewrite hVal.
    exact: (hNot hzQ).
  by rewrite hEmpty (measure_empty hH).
have hUnit : measure_almost_everywhere gamma [set z : UT | VN (g (set_val z)) = 1].
  apply: (@measure_almost_everywhere_mono R UT gamma hGamma _ _ _ hCarried)=> z hQz.
  pose q : QT := exist _ (set_val z) (mem_set hQz).
  change (VN (g (set_val q)) = 1).
  rewrite (hOn q) (@current_simple_vector_euclidean_norm R h2 n m (eta q)
    (fun _ => submanifold_orienting_simple hEta q)).
  exact: submanifold_orienting_unit hEta q.
have hDensityCarrier : measure_almost_everywhere gamma [set z : UT |
    exists q : QT, set_val q = set_val z /\ g (set_val z) = eta q].
  apply: (@measure_almost_everywhere_mono R UT gamma hGamma _ _ _ hCarried)=> z hQz.
  pose q : QT := exist _ (set_val z) (mem_set hQz).
  exists q; split; [reflexivity|exact: hOn q].
have hBalls r (hR : 0 < r) (_ : r < 1) :
    exists mass : R, gamma (metric_closed_ball bU r) = mass%:E /\ 0 < mass.
  have hBallSet : Q `&` (set_val @` metric_closed_ball bU r) =
      Q `&` (@metric_closed_ball R XT (set_val bU) r).
    apply/seteqP; split.
    - move=> x [hQx [z hz hVal]]; split; first exact hQx.
      by rewrite -hVal.
    - move=> x [hQx hx]; split; first exact hQx.
      pose z : UT := exist _ x (mem_set (@hQU x hQx)).
      exists z; [exact hx|reflexivity].
  have hFiniteBall : (gamma (metric_closed_ball bU r) < +oo)%E.
    rewrite /gamma /open_subspace_measure /measure_restrict hBallSet.
    apply: (le_lt_trans _ hFinite).
    apply: (measure_mono hH); by move=> x hx; exact hx.1.
  have hNonzero : gamma (metric_closed_ball bU r) <> 0%E.
    move=> hZero.
    have hOpen := @metric_open_ball_open R XT (set_val bU) r.
    have hAt : mdist (set_val bU : XT) (set_val b) < r.
      by rewrite hSame mdistxx.
    have hNonnull := @submanifold_relative_open_hausdorff_nonzero R n m Q
      [set x : XT | mdist (set_val bU : XT) x < r] (set_val b)
      hQ hOpen (set_valP b) hAt.
    apply: hNonnull.
    rewrite -inner_own_norm_hausdorff.
    have hZeroH : H (Q `&` @metric_closed_ball R XT (set_val bU) r) = 0%E.
      by move: hZero; rewrite /gamma /open_subspace_measure /measure_restrict hBallSet.
    apply: (measure_null_subset hH _ hZeroH).
    move=> x [hQx hX]; split; [exact hQx|exact: ltW hX].
  have hFiniteNumber : gamma (metric_closed_ball bU r) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative hGamma _)); exact hFiniteBall.
  pose mass := fine (gamma (metric_closed_ball bU r)).
  have hMass : gamma (metric_closed_ball bU r) = mass%:E.
    by rewrite /mass (fineK hFiniteNumber).
  exists mass; split; first exact hMass.
  have hNonnegative := measure_nonnegative hGamma (metric_closed_ball bU r).
  rewrite hMass lee_fin in hNonnegative.
  have hMassNonzero : mass != 0.
    apply/eqP=> hMassZero; apply: hNonzero.
    by rewrite hMass hMassZero.
  by rewrite lt_neqAle eq_sym hMassNonzero hNonnegative.
exact: (@current_positive_continuous_relative_orientation R h2 n m U hU
  gamma (fun z : UT => g (set_val z)) c hC T hRep hUnit hT Q eta
  (submanifold_orienting_continuous hEta) hDensityCarrier b bU hSame 1 ltr01 hBalls).
Qed.
End PositiveManifoldOrientation.
