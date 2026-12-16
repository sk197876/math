(** Menne (2013), Lemma 3.6, p. 725. Select a Borel
    version of a quadratic Sobolev gradient without changing
    any coordinate weak derivative or its square moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanBallVolume Hom FiniteCoordinates
  InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric NormMetricScaleContinuity
  CoveringFamilyUP ClassOneWeakHarmonic EllipticInwardBalls MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic BorelFunctionUP BorelFunctionBasic
  MeasurableFunctionUP MeasurableAlmostModification MeasurableTotalBasic
  PartialFunctionBasic SummableRealFunctionUP RadialHolderExtensionPolar EllipticL2 MeasureLpNorm
  TotalScalarLpUP.
From Giusti2003 Require Import BoundaryEnergyPassage.
From GT2001 Require Import WeakDerivative WeakDerivativeRepresentative SobolevTraceGradientApproximation SobolevLocalIntegrability.
From Menne2013 Require Import BallGradientBorelRepresentative DirichletGradientCoordinateMoments.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BorelSobolevGradient.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation E := (real_norm_metric_space hN).
Local Notation HT := (inner_metric_space hH).
Local Notation T := (inner_metric_space hX).
Local Notation ex := (@coordinate_basis R m).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (a : T) (r : R).
Hypothesis hr : 0 < r.
Local Notation B := (metric_open_ball a r).
Local Notation hB := (@elliptic_euclidean_ball_interior R m a r).
Local Notation mu := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure hLeb B).
Local Notation M F := (is_measure_measurable_function mu (partial_function_total (F : T -> HT))).
Local Notation I F b := (is_measure_integral mu (real_total_integrand (fun x : T => (N (F x))^+2)) b%:E).
Local Notation L F := (total_scalar_lp mu (2:R)%:E F).
Local Notation Lp F := (measure_lp_norm mu N 2 (partial_function_total (F : T -> E))).

Theorem menne_3_6_borel_quadratic_sobolev_gradient (u : X -> Y) (F : X -> H) b :
  M F -> I F b ->
  (forall i j, has_weak_derivative hB (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (ex i) j)) ->
  exists W : T -> E, is_borel_function W /\
    measure_almost_everywhere mu [set x : T | F x=W x] /\ M W /\ I W b /\
    forall i j, L (fun x => W x (ex i) j) /\
      has_weak_derivative hB (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => W x (ex i) j).
Proof.
move=> hF hI hWeak.
have hFM := @elliptic_inner_norm_measurable R T mu H dot hH _ hm hF.
have [W [hW [hEq hNorm]]] := @menne_3_6_ball_gradient_borel_version R m k a r hr F hFM.
have hEqM : measure_almost_equal mu (partial_function_total (F : T -> HT)) (partial_function_total (W : T -> HT)).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hEq)=> x hx.
  change (F x=W x) in hx.
  exists (W x : HT); split; last by [].
  exact hx.
have hWM := @measurable_function_almost_equal R T HT mu hm _ _ hF hEqM.
have hIW : I W b.
  apply: (@measure_integral_almost_equal R T mu hm _ _ _ hI).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hEq)=> x hx.
  change (F x=W x) in hx.
  exists ((N (W x))^+2)%:E; by rewrite !real_total_integrand_graph hx.
have h0 : 0 <= b.
  have e := @total_integral_nonnegative R T mu _ _ hm (fun x => sqr_ge0 (N (F x))) hI.
  by move: e; rewrite lee_fin.
have hp : 1 <= (2:R) := ler1n R 2.
have eNorm : Lp W=(Num.sqrt b)%:E.
  rewrite -(hNorm _ hp).
  exact: (@giusti_quadratic_mean_norm R T H dot hH mu hm F b h0 hF hI).
have [_ [_ hLp]] := @menne_3_2_gradient_lp_coordinates R T m k mu hm W 2 _ hp hWM eNorm.
pose c := @euclidean_unit_ball_volume R m * r^+m.
have hc : 0 <= c := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hr)).
have hMass : mu setT=c%:E.
  rewrite /measure_restrict setIT.
  have e : B=[set x : T | `|x-a|<r] by apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
exists W; split; first exact hW.
split; first exact hEq.
split; first exact hWM.
split; first exact hIW.
move=> i j; split; first exact: (hLp (i,j)).
apply: (@gt_7_16_weak_derivative_change_representative R m 1%N B hB
  (@elliptic_open_ball_measurable R m a r) (gt_one_coordinate_multiindex i) _ (fun x => F x (ex i) j)).
- exact: hWeak.
- exact: (@gt_7_22_lp_locally_integrable R m B 2 c _ (ltr1n R 2) hc hMass (hLp (i,j))).
apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hEq)=> x hx.
change (F x (ex i) j=W x (ex i) j).
by change (F x=W x) in hx; rewrite hx.
Qed.
End BorelSobolevGradient.
