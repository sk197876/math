(** OpenAI (2026), Corollary 2.8. The weighted estimate
    for the mass error. See blueprint eq:lt:weighted-scalar. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp cardinality classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralComparison MeasureFiniteCharacteristicIntegral
  PartialExtendedOrderLoci RealMetricBackground CharacteristicFunctionUP
  CharacteristicFunctionSealed FiniteCoverMeasureBounds FiniteSetEnumerationSplit.

From Federer Require Import MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureDensity MeasureSubsetIntegral MeasureUpperIntegralMonotone
  PartialZeroExtension PartialFunctionBasic SummableRealFunctionUP
  RealTotalCharacteristicBounds.

From OpenAI2026aer Require Import WeightedBounds BoundedMultiplicity WeightedCover
  GaussianRadius GaussianKernel GaussianPacking.
From Federer Require Import CoveringFamilyUP MetricClosedBalls EuclideanInnerProduct
  InnerMetric TopologicalBorel BorelFunctionUP RealExponentialUP RealExponentialSealed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope card_scope.

Section GaussianCover.
Variables (R : realType) (m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Variables (x : X) (s t : R).
Local Notation B := (@metric_open_ball R X).
Local Notation C := (@metric_closed_ball R X).
Local Notation r := (aer_gaussian_radius x s).
Local Notation h y := (r y/24).
Local Notation I := (C x (t*s)).
Local Notation O := (C x ((t+1)*s)).
Local Notation disjoint S := (forall y z, S y -> S z -> y != z ->
  forall w, C y (h y) w -> C z (h z) w -> False).
Hypothesis sp : 0 < s.
Variables (mu nu : set X -> \bar R) (L : R).
Local Notation G := (aer_gaussian x s m).
Local Notation wt eta := (measure_with_density eta (real_total_integrand G)).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation A y := (B y (r y/4)).
Local Notation Z y := (B y (r y)).
Hypotheses (mm : is_measure mu) (mn : is_measure nu)
  (bm : forall B0, borel_set B0 -> measure_measurable mu B0)
  (bn : forall B0, borel_set B0 -> measure_measurable nu B0)
  (ln : 0 <= L).

(** Source for [aer_gaussian_patch]: blueprint eq:lt:weighted-scalar.
    The local estimate of Lemma 2.5 gives the corresponding
    estimate with Gaussian density. *)
Lemma aer_gaussian_patch y :
  (mu (A y) <= L%:E * nu (Z y))%E ->
  (wt mu (A y) <= ((E 1)^+2*L)%:E * wt nu (Z y))%E.
Proof.
move=> le.
have mi := @bm _ (open_borel_set (metric_open_ball_open y (r y/4))).
have mo := @bn _ (open_borel_set (metric_open_ball_open y (r y))).
have rp := (andP (aer_gaussian_radius_range x sp y)).1.
have sub : r y/4 <= r y by rewrite ler_pdivrMr //; apply: (ler_peMr (ltW rp)); rewrite ler1n.
apply: (aer_weighted_patch mm mn ln (real_exponential_positive laws 1)
  mi mo (aer_gaussian_positive x m sp y) _ _ le).
- by move=> z hz; exact (aer_gaussian_comparison m sp (le_trans (ltW hz) sub)).2.
by move=> z hz; exact (aer_gaussian_comparison m sp (ltW hz)).1.
Qed.

(** Source for [aer_gaussian_sum]: blueprint eq:lt:weighted-scalar.
    Apply the local estimate only on the chosen finite family
    of centres. Its cardinality does not enter the coefficient. *)
Theorem aer_gaussian_sum (S : set X) :
  finite_set S -> S `<=` I -> disjoint S ->
  (forall z, I z -> exists y, S y /\ A y z) ->
  (forall y, S y -> (mu (A y) <= L%:E * nu (Z y))%E) ->
  (wt mu I <= ((E 1)^+2*L*100^+m)%:E * wt nu O)%E.
Proof.
move=> fs sub sep cover local.
have pos y := ltW (aer_gaussian_positive x m sp y).
have nn := real_total_nonnegative_almost mn pos.
have mw := measure_with_density_is_measure mm (real_total_nonnegative_almost mm pos).
have nw := measure_with_density_is_measure mn nn.
have mo := measure_with_density_measurable mn nn
  (@bn _ (closed_borel_set (@metric_closed_ball_closed R X x ((t+1)*s)))).
have inc y (sy : S y) : Z y `<=` O.
  by move=> z yz; apply: (aer_gaussian_enclosure sp (sub _ sy)); exact (ltW yz).
have meas y (_ : S y) := measure_with_density_measurable mn nn
  (@bn _ (open_borel_set (metric_open_ball_open y (r y)))).
have overlap z :
    ((#|` fset_set (S `&` [set y | Z y z])|)%:R : R) <= 100^+m.
  have dis : disjoint (S `&` [set y | Z y z]).
    by move=> u v [su _] [sv _]; exact (sep u v su sv).
  exact (aer_gaussian_packing sp dis (fun y hy => ltW hy.2)).2.
have cn := mulr_ge0 (sqr_ge0 (E 1)) ln.
have kp := exprn_gt0 m (ltr0n R 100).
exact (aer_cover_comparison mw nw cn kp fs mo cover inc meas overlap
  (fun y sy => aer_gaussian_patch (local y sy))).
Qed.

(** Source for [aer_corollary_2_8_scalar]: OpenAI (2026),
    Corollary 2.8, blueprint eq:lt:weighted-scalar.
    The local estimates at the available centres suffice. *)
Theorem aer_corollary_2_8_scalar :
  0 <= t ->
  (forall y, I y -> (mu (A y) <= L%:E * nu (Z y))%E) ->
  (wt mu I <= ((E 1)^+2*L*100^+m)%:E * wt nu O)%E.
Proof.
move=> tn local.
have [S [fs sub sep cover]] := aer_gaussian_cover x sp tn.
exact (aer_gaussian_sum fs sub sep cover (fun y sy => local y (sub _ sy))).
Qed.
End GaussianCover.
