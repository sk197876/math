(** Giusti (2003), section 10.3, Theorem 10.15.
    Transfer the interpolated bound to any quadratic Dirichlet
    gradient solving the same signed Laplace equation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts HilbertFormCompactness RealNormUP NormMetric HomCompositionDeterminant
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  EuclideanCoordinateMetric FiniteCoordinates FieldCoordinateFunctional Hom NormDifferentialUP
  CoveringFamilyUP MetricClosedBalls EllipticInwardBalls MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP
  ExtendedRealOrderLimit EllipticSystemForms CurrentMapDifferential ClassOneWeakHarmonic MeasureIntegralUniqueness.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import DirichletGradientAssembly BoundaryTangentialGradientMoment BoundaryScalarProjectionMoment.
From Federer Require Import EuclideanBallVolume EllipticL2 FiniteNormMetricPolish
  EuclideanDistributionMeasureContext BorelFunctionBasic MeasurableTotalBasic
  TotalScalarLpClosure TotalScalarLpLattice RealPower RealPowerNaturalHausdorff FiniteBorelProductRestriction
  RadialHolderExtensionPolar MeasureAlmostUP MeasureAlmostBasic MeasureIntegralGraphEquivalence.
From Giusti2003 Require Import StampacchiaMeasurableTruncations StampacchiaEuclideanBallInterpolation
  StampacchiaClosedBallRestriction StampacchiaFiniteMeasureInclusion MarcinkiewiczLevelSplit DirichletEuclideanMeasurability.
From Giusti2003 Require Import DirichletBallPoissonData DirichletPoissonDataBounds DirichletPoissonDataAdditive.
From Federer Require Import NormOpenDomainLaws.
From Giusti2003 Require Import BoundaryMeasurableScalarProduct BoundaryHessianCentredComparison BoundaryBoundedVolumeMoments.
From Giusti2003 Require Import DirichletDivergenceData DirichletDivergenceGradientLinearity
  DirichletBallDivergenceInterpolation.
From Federer Require Import MeasureIntegralAlmostEquality.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletDivergenceGradientEstimate.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation e := (@coordinate_basis R m).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ball := [set x : E | NX (x-(0:E)) < 1].
Local Notation hU := (@norm_open_ball_domain_interior R X NX (inner_norm_real_norm hX) (0:E) 1).
Local Notation nu := (measure_restrict Leb ball).
Local Notation hn := (measure_restrict_is_measure hLeb ball).
Local Notation I f a := (is_measure_integral nu (real_total_integrand f) a%:E).
Local Notation M V f := (is_measure_measurable_function nu (partial_function_total (f : E -> V))).
Local Notation LY := (total_scalar_lp nu (2:R)%:E).
Local Notation D f := (@current_map_differential R m k ball f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation SY f := (fun x => (NY (f x))^+2).
Local Notation SH f := (fun x => (NH (f x))^+2).
Local Notation Hessian := ('I_m -> 'I_m -> 'I_k -> X -> R).
Local Notation total W := (fun x => \sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).

Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation YN := (real_norm_metric_space GY).
Local Notation HN := (real_norm_metric_space GH).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation Col W := (fun i x => build (fun l j => W l i j x)).
Local Notation V0 := (@euclidean_unit_ball_volume R m).
Local Notation OB := (@metric_open_ball R E).
Local Notation Closed := (@metric_closed_ball R E (0:E) 1).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation Mu := (mu Closed).
Local Notation I0 f a := (is_measure_integral Mu (real_total_integrand f) a%:E).
Local Notation Pp f p := (fun x => real_power (NH (f x)) p).
Local Notation Valid f := (is_measure_measurable_function Mu (partial_function_total (f : E -> HN))).
Local Notation input f := (Valid f /\ exists a, I0 (Pp f 2) a).
Local Notation packet f := (@giusti_10_57_divergence_data R n k (0:E) 1 f).

Theorem giusti_10_15_unit_ball_laplace_divergence_apriori p : 2 <= p ->
  exists C, 0 <= C /\
    forall (f F : X -> H) a b (theta : nat -> X -> Y) (b_j : nat -> R),
      Valid f -> I0 (Pp f p) a -> M HT F -> I (SH F) b ->
      (forall phi, is_elliptic_system_test ball phi -> exists s : R,
        I (fun x => dotH (F x) (D phi x)) s /\
        I (fun x => dotH (f x) (D phi x)) s) ->
      (forall j, is_elliptic_system_test ball (theta j)) ->
      (forall j, M HT (fun x => D (theta j) x-F x) /\
        I (SH (fun x => D (theta j) x-F x)) (b_j j)) ->
      Lim b_j -> exists c, I (Pp F p) c /\ 0 <= c <= C*a.
Proof.
move=> hp.
have [C [hC hExist]] := @giusti_10_15_unit_ball_laplace_divergence_gradient R n k p hp.
exists C; split=> // f F a b theta b_j hf ha hF hb hEq hTests hErr hLim.
have [P [c [hc hCB]]] := @hExist f a hf ha.
pose G (j : bool) := if j then F else divergence_gradient P.
pose phi (j : bool) := if j then theta else divergence_test P.
pose q (j : bool) := if j then b else divergence_gradient_moment P.
pose qj (j : bool) := if j then b_j else divergence_gradient_error P.
pose lambda (j : bool) : R := if j then 1 else -1.
have hG j : M HT (G j) /\ I (SH (G j)) (q j).
  by case: j; [exact: (conj hF hb)|exact: divergence_gradient_quadratic P].
have hEqG j : forall psi, is_elliptic_system_test ball psi -> exists s : R,
    I (fun x => dotH (G j x) (D psi x)) s /\ I (fun x => dotH (f x) (D psi x)) s.
  by case: j; [exact: hEq|exact: divergence_equation P].
have hTestG j : forall l, is_elliptic_system_test ball (phi j l).
  by case: j; [exact: hTests|exact: divergence_smooth_test P].
have hErrG j : forall l, M HT (fun x => D (phi j l) x-G j x) /\
    I (SH (fun x => D (phi j l) x-G j x)) (qj j l).
  by case: j; [exact: hErr|exact: divergence_gradient_convergence P].
have hLimG j : Lim (qj j).
  by case: j; [exact: hLim|exact: (divergence_convergence P).2].
have hZero x : \sum_j lambda j *: f x = 0.
  rewrite big_bool /lambda.
  change ((1:R)*:f x+(-1:R)*:f x=0).
  by rewrite scale1r scaleN1r subrr.
have hAe := @giusti_10_57_divergence_gradient_zero_combination R m k bool ball G
  (fun _ => f) phi q (fun _ => divergence_load_moment P) qj lambda hG
  (fun _ => divergence_load_quadratic P) hEqG hTestG hErrG hLimG hZero.
exists c; split=> //.
apply: (@measure_integral_almost_equal R E nu hn _ _ _ hc).
apply: (@measure_almost_everywhere_mono R E nu hn _ _ _ hAe)=> x hx.
have hEqual : F x=divergence_gradient P x.
  apply: subr0_eq.
  change ((\sum_j lambda j *: G j x)=0) in hx.
  move: hx; rewrite big_bool /G /lambda.
  change ((1:R)*:F x+(-1:R)*:divergence_gradient P x=0 -> F x-divergence_gradient P x=0).
  by rewrite scale1r scaleN1r.
exists ((Pp F p x)%:E).
by rewrite !real_total_integrand_graph hEqual.
Qed.
End DirichletDivergenceGradientEstimate.
