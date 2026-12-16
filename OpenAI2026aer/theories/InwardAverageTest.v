(** OpenAI (2026), Lemma 8.1. The comparison test on a fixed fraction of the ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace OrthonormalFamilies
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear
  TangentConeUP EuclideanSubmanifoldUP NormDifferentialLocal.
From Allard Require Import AllardFiniteTangentProjector.
From OpenAI2026aer Require Import OperatorCalculus ChartCoordinates CoordinateGradient
  FieldLocalisation ShapeTrace VariationContinuity.

From Federer Require Import RealMetricBackground MetricSubsetBackground MetricClosedBalls
  CompactSupportFunctionUP CompactSupportFunctionLattice.
From OpenAI2026aer Require Import ChartLocal ChartPullback.
From OpenAI2026aer Require Import CompactPatchTest.

From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral.
From OpenAI2026aer Require Import MassExcess TotalVariation MassVariation.
From OpenAI2026aer Require Import ParametricDivergence.

From Federer Require Import MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP
  PartialFunctionBasic MeasurableFunctionUP BorelFunctionUP BorelFunctionBasic
  TopologicalBorel SummableRealArithmetic.
From OpenAI2026aer Require Import RealIntegrals SignedChartAction VariationTest MassLinear.

From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact CoveringFamilyUP
  CharacteristicFunctionUP CharacteristicFunctionSealed InnerNormDifferential.
From OpenAI2026aer Require Import MeanCutoff InwardCutoffProfile InwardWeightEstimate
  InwardSignedWeight BaseDistance InwardChartRadius InwardContinuous
  InwardDual InwardChartMass SelectionMeasure WeightedImage.
From Federer Require Import StieltjesDistributionFunction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardAverageTest.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Variables (S W : set X) (A K : set Y) (phi : V -> T) (psi : T -> V).
Local Notation patch := (psi @` K).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r patch)).
Local Notation probe := (@compactly_supported_continuous_functions R Y).
Local Notation back := (aer_chart_lift phi psi K).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (ck : compact K) (ka : K `<=` A).
Local Notation line := (real_line_metric R).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (f df : R -> R) (M r e : R).
Hypotheses (profile : aer_inward_profile f df M)
  (rp : 0 < r) (range : 0 < e <= 1/32)
  (inside : forall x, NT x < r -> K x).
Local Notation c := (1/4:R).
Local Notation cut := (aer_inward_profile_cut profile).
Local Notation ob := (@metric_open_ball R Y 0).
Local Notation cb := (@metric_closed_ball R Y 0).
Local Notation lo := (c*r).
Local Notation hi := ((c+e)*r).
Local Notation inner := (psi @` ob lo).
Local Notation outer := (psi @` ob hi).


(** Source for [aer_inward_fixed_weight]: blueprint eq:in:localscalar.
    The profile and the relative radii are fixed before
    shrinking the comparison ball. *)
Definition aer_inward_fixed_weight (x : Y) := f (2+(NT x-lo)/(e*r)).

Local Notation w := aer_inward_fixed_weight.
Local Notation g := (back w).

(** Source for [aer_inward_fixed_size]: blueprint eq:in:localscalar. *)
Lemma aer_inward_fixed_size :
  0 < e*r /\ lo <= hi /\ hi <= r/2.
Proof.
have [ep es] := andP range.
have pos := mulr_gt0 ep rp.
have small := ler_wpM2r (ltW rp) es.
by rewrite mulrDl; split=> //; split; lra.
Qed.

(** Source for [aer_inward_fixed_values]: blueprint eq:in:localscalar. *)
Lemma aer_inward_fixed_values x :
  [ /\ 0 <= w x <= 1, (NT x <= lo -> w x = 1) & (hi <= NT x -> w x = 0) ].
Proof.
have [pos _] := aer_inward_fixed_size.
split; first exact (aer_mean_range cut _).
- move=> near; apply: (aer_mean_inner cut).
  have le : (NT x-lo)/(e*r) <= 0 by rewrite ler_pdivrMr // mul0r subr_le0.
  lra.
move=> far; rewrite mulrDl in far.
have le : 1 <= (NT x-lo)/(e*r) by rewrite ler_pdivlMr // mul1r; lra.
exact (aer_mean_outer cut (ltac:(by lra) : 3 <= 2+(NT x-lo)/(e*r))).1.
Qed.

(** Source for [aer_inward_fixed_compact]: blueprint eq:in:localscalar.
    Compact support is needed for the action on the chart.
    The function vanishes already on the outer sphere. *)
Theorem aer_inward_fixed_compact : probe w.
Proof.
have [pos _] := aer_inward_fixed_size.
split; last first.
  apply: (subclosed_compact (@real_function_support_closed R Y w)
    (@euclidean_closed_metric_ball_compact R m 0 hi)).
  apply: (@real_function_support_in_closed_set R Y w _ (@metric_closed_ball_closed R Y 0 hi)).
  move=> x out; have [_ _ zero] := aer_inward_fixed_values x.
  apply: zero; rewrite leNgt; apply/negP=> nx; apply: out.
  by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0 ltW.
have mp := lt_le_trans ltr01 (aer_inward_profile_constant profile).
apply: (@aer_inward_lipschitz_continuous R Y w (e*r) M pos mp)=> x y.
apply: (le_trans (ler_wpM2r (ltW pos) (aer_inward_profile_lipschitz profile _ _))).
rewrite -mulrA; apply: (ler_wpM2l (ltW mp)).
have eqn : 2+(NT x-lo)/(e*r)-(2+(NT y-lo)/(e*r)) = (NT x-NT y)/(e*r) by ring.
by rewrite eqn normrM normfV (gtr0_norm pos) divfK ?gt_eqF // inner_metric_distanceE;
  exact: inner_norm_reverse_triangle.
Qed.

(** Source for [aer_inward_fixed_ambient]: blueprint eq:in:localscalar. *)
Lemma aer_inward_fixed_ambient y :
  [ /\ 0 <= g y <= 1, (inner y -> g y = 1) & (~ outer y -> g y = 0) ].
Proof.
have [_ [le tiny]] := aer_inward_fixed_size.
split.
- case: (pselect (patch y))=> py.
  + by rewrite (aer_chart_lift_on _ _ py); have [ok _ _] := aer_inward_fixed_values (phi y).
  by rewrite (aer_chart_lift_off _ _ py) lexx ler01.
- move=> [x cx <-].
  have low : NT x < lo by move: cx; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0.
  have kx := @inside x (ltac:(by move: rp; lra)).
  have px : patch (psi x) by exists x.
  rewrite (aer_chart_lift_on _ _ px) (norm_coordinate_cancel chart (@ka _ kx)).
  by have [_ one _] := aer_inward_fixed_values x; exact (one (ltW low)).
move=> out; case: (pselect (patch y))=> py; last exact (aer_chart_lift_off _ _ py).
rewrite (aer_chart_lift_on _ _ py).
have [_ _ zero] := aer_inward_fixed_values (phi y).
apply: zero; rewrite leNgt; apply/negP=> low; apply: out.
exists (phi y); first by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0.
by move: py=> [x kx <-]; rewrite (norm_coordinate_cancel chart (@ka _ kx)).
Qed.

Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation law := (@CharacteristicFunction.laws R X).

(** Source for [aer_inward_fixed_integral]: blueprint eq:in:localscalar.
    Estimate either integral by the masses of the two balls. *)
Theorem aer_inward_fixed_integral (mu : set X -> \bar R) :
  is_measure mu -> (forall Z, borel_set Z -> measure_measurable mu Z) ->
  (mu patch < +oo)%E ->
  exists a, int mu g a /\ (mu inner <= a%:E <= mu outer)%E.
Proof.
move=> mm bm finite.
have [_ [le tiny]] := aer_inward_fixed_size.
have high x : `|w x| <= 1.
  have [/andP[nn cap] _ _] := aer_inward_fixed_values x.
  by rewrite ger0_norm.
have [a integral] := aer_inward_chart_integral chart ck ka mm bm finite ler01
  aer_inward_fixed_compact high.
have annulus t (th : t <= hi) :
    exists z : R, mu (psi @` ob t) = z%:E /\ int mu (chi (psi @` ob t)) z.
  have sub : ob t `<=` K.
    move=> x x0; apply: inside.
    by move: x0; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0; move: rp; lra.
  have bound : psi @` ob t `<=` patch by move=> y [x x0 <-]; exists x; first exact (sub _ x0).
  have real0 : mu (psi @` ob t) \is a fin_num.
    rewrite ge0_fin_numE; last exact (measure_nonnegative mm _).
    exact (le_lt_trans (measure_mono mm bound) finite).
  have borel0 := (aer_selection_image chart ck ka).2 _ sub (open_borel_set (@metric_open_ball_open R Y 0 t)).
  exists (fine (mu (psi @` ob t))).
  by rewrite (fineK real0); split=> //; exact (aer_characteristic_integral mm (bm _ borel0)).
have [u [iu cu]] := annulus _ le.
have [v [iv cv]] := annulus _ (lexx _).
exists a; split=> //.
rewrite iu iv !lee_fin; apply/andP; split.
- apply: (real_total_integral_le mm cu integral)=> y.
  have [/andP[nn _] one _] := aer_inward_fixed_ambient y.
  case: (pselect (inner y))=> iy.
  + by rewrite (characteristic_on_set (law _) iy) (one iy).
  by rewrite (characteristic_off_set (law _) iy).
apply: (real_total_integral_le mm integral cv)=> y.
have [/andP[_ cap] _ zero] := aer_inward_fixed_ambient y.
case: (pselect (outer y))=> iy; first by rewrite (characteristic_on_set (law _) iy).
by rewrite (characteristic_off_set (law _) iy) (zero iy).
Qed.

Variables (U : set X) (s rho : V -> R) (u : V -> V).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho)
  (far : forall y, S y -> ~ W y -> r^+2 <= s y).

(** Source for [aer_inward_fixed_region]: blueprint eq:in:localscalar.
    Express the support condition in terms of the squared
    distance on the reference manifold. *)
Theorem aer_inward_fixed_region :
  aer_inward_continuous S s r g /\
  forall y, g y <> 0 -> s y <= (r/2)^+2.
Proof.
split; last first.
  move=> y nz.
  have [_ _ zero] := aer_inward_fixed_ambient y.
  case: (pselect (outer y))=> [[x cx <-]|out]; last by exfalso; exact (nz (zero out)).
  have low : NT x < hi by move: cx; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0.
  have [_ [_ tiny]] := aer_inward_fixed_size.
  have ax := @ka _ (@inside x (ltac:(by move: rp; lra))).
  rewrite (aer_inward_chart_square chart dist normal ax).
  exact (lerXn2r 2 (inner_norm_nonnegative hA _) (ltW (divr_gt0 rp (ltr0n R 2)))
    (le_trans (ltW low) tiny)).
move=> Z y cy into near.
have which z := aer_inward_base_inside chart dist normal far (into z) (near z).
have eqn : (fun z => g (y z)) = (fun z => w (phi (y z))).
  apply: funext=> z.
  have [wy _ hx] := which z.
  have low : NT (phi (y z)) < r by move: hx rp; rewrite /= !expr2; nra.
  apply: aer_chart_lift_on.
  by exists (phi (y z)); [exact (@inside _ low)|exact (norm_coordinate_base_inverse chart (into z) wy)].
rewrite eqn=> z.
have [wy _ _] := which z.
have cp := @aer_euclidean_class_continuous R n m W phi (y z)
  (norm_class_continuous (norm_coordinate_class_forward chart)) wy.
exact (continuous_comp (continuous_comp (cy z) cp) (aer_inward_fixed_compact.1 _)).
Qed.
End InwardAverageTest.
