(** Federer (1969), 4.1.31, p. 390:
    a continuous relative orientation determines
    the original normalized partial field
    at every carrier point with positive
    finite small balls. Almost-everywhere density
    agreement is used only inside actual
    ball integrals, not as a substitute domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric
  RealMetricBackground MetricSubsetBackground NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms PairingLinear CurrentCoefficientNorms
  CurrentDualNorm RealFunctionalNormUP ContinuousRealFunctional
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CurrentMultivectorDual MultivectorDualSealed CurrentOrientationSealed
  CurrentOrientationLocalOscillation MetricClosedBalls
  MeasureUP MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RelativeContinuousOrientation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (A_m X R^o m).
Local Notation V := (exterior_power X m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation NY := (@current_form_comass R h2 n m).
Local Notation hNY := (@current_form_comass_real_norm R h2 n m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Local Notation ed := (@MultivectorDual.evaluation R X m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (metric_subset (U : set XT)).
Variable T : @current_space R h2 n U hU m.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Variable Q : set X.
Hypothesis hQU : Q `<=` U.
Local Notation QT := (metric_subset (Q : set XT)).
Variable eta : QT -> VT.
Hypothesis hEta : continuous eta.
Hypothesis hDensity : measure_almost_everywhere mu
  [set z | exists q : QT, set_val q = set_val z /\ xi z = eta q].

(** Source for [current_relative_continuous_orientation_at_point]:
    the original scalar mean error
    tends to zero at EVERY point
    of the continuous relative field,
    as in the representability postscript
    of 4.1.31, p. 390.
    No ambient continuous extension of eta
    and no whole-current finite mass is required. *)
Theorem current_relative_continuous_orientation_at_point
    (b : QT) (bU : UT) (hSame : set_val b = set_val bU) (cap : R) :
  0 < cap ->
  (forall r : R, 0 < r -> r < cap ->
    exists mass : R, mu (metric_closed_ball bU r) = mass%:E /\ 0 < mass) ->
  partial_function_graph (@CurrentOrientation.value R h2 n m U hU T hT)
    bU (eta b).
Proof.
move=> hCap hFinite.
have hMu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU T hT)).
apply: (@current_orientation_from_local_oscillation R h2 n m U hU T hT
  bU (eta b) cap hCap hFinite)=> y e hE.
have hPairContinuous : continuous (fun v : VT => (ed v y : real_line_metric R)).
  have hBound : forall v : V, `|pairing_left y v| <= NY y * VN v.
    move=> v; rewrite pairing_leftE -(@MultivectorDual.laws R X m v y) mulrC.
    exact: real_functional_norm_bound (@current_multivector_dual_norm R h2 n m v) y.
  have hPair := @bounded_real_functional_continuous R V VN hVN (pairing_left y)
    (NY y) (real_seminorm_nonnegative hNY.1 y) hBound.
  have hEqual : (fun v : VT => (ed v y : real_line_metric R)) =
      (fun v : VT => (pairing_left y v : real_line_metric R)).
    apply: funext=> v; rewrite pairing_leftE; exact: MultivectorDual.laws.
  by rewrite hEqual.
pose scalar := fun q : QT => (ed (eta q) y : real_line_metric R).
have hScalar : continuous scalar.
  move=> q; exact (@continuous_comp QT VT (real_line_metric R) eta
    (fun v : VT => (ed v y : real_line_metric R)) q (@hEta q) (@hPairContinuous (eta q))).
pose target := [set z : real_line_metric R | mdist (scalar b) z < e].
have hTarget : nbhs (scalar b) target.
  apply: (metricType_numDomainType.nbhs_mdistP (scalar b) target).2.
  exists e=> // z hz; exact hz.
have hSource := hScalar b target hTarget.
have [d hD hLocal] := (metricType_numDomainType.nbhs_mdistP b _).1 hSource.
exists (d / 2); split; first by rewrite divr_gt0 // ltr0n.
move=> r hR hSmall.
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (@measure_almost_everywhere_mono R UT mu hMu _ _ _ hDensity)=> z [q [hPoint hXi]] hBall.
have hDistance : mdist b q < d.
  have hBound : mdist b q <= r.
    change (mdist (set_val b : XT) (set_val q : XT) <= r).
    rewrite hSame hPoint; exact hBall.
  have hRLess : r < d by lra.
  exact: le_lt_trans hBound hRLess.
have hValue := hLocal q hDistance.
change (is_true (`|ed (eta b) y - ed (eta q) y| < e)) in hValue.
change (is_true (ed (eta b) y - e <= ed (xi z) y <= ed (eta b) y + e)).
rewrite hXi; apply/andP; split; move: hValue; rewrite ltr_norml=> /andP [hLower hUpper]; lra.
Qed.
End RelativeContinuousOrientation.
