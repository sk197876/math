(** Menne (2012), proof of Lemma 6.1. Apply the mean-potential
    estimate of Gilbarg--Trudinger 7.16 to the scalar evaluation
    in the direction of the vector's displacement from its mean. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  InnerNormalization InnerConvex InnerProductUP InnerProductLaws Bilinear Hom HilbertFormCompactness RealNormUP NormMetric
  NormClassOneUP NormClassZeroPostcompose NormDifferentialUP NormDifferentialFiniteCalculus
  NormBoundedLinearTopology RegularityLinearCalculus ContinuousRealFunctional RealMetricBackground ScalarInnerProduct
  EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanBallVolume
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureSubsetIntegral MeasureVectorIntegralUP
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness PartialFunctionUP PartialFunctionBasic PartialFunctionPostcomposition
  SummableRealFunctionUP BorelFunctionUP TopologicalBorel BorelRegularMeasureUP
  RestrictedIntegralIdentity AdmissibleDeformationRectifiableRestriction
  RealTotalCharacteristicBounds MeasureNonnegativeIntegral RealPower.
From GT2001 Require Import PotentialMeanMeasurableSubset.
From Menne2012 Require Import InterpolationKernelMeasurability InterpolationWeakPotential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationVectorMeanPotential.
Variables (R : realType) (m k : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation X := (inner_metric_space (IP m)).
Local Notation Y := (real_norm_metric_space (hN k)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation abs := (fun z : R^o => `|z|).
Variables (U A : set X) (x : X) (u : E m -> E k) (Du : E m -> Hom (E m) (E k)).
Variables (f : X -> real_line_metric R) (a : E k) (diam area volume b M : R).
Local Notation mean := (volume^-1*:a).
Local Notation average := (measure_restrict Leb A).

Theorem menne_6_1_smooth_vector_mean_potential :
  (0 < m)%N -> 0 < diam -> 0 < volume -> open U -> is_inner_convex U -> U x ->
  measure_measurable Leb A -> A `<=` U -> (forall y, U y -> N m (y-x) <= diam) ->
  is_norm_class_one_field (N m) (N k) setT u Du ->
  is_borel_function f -> (forall y, 0 <= f y) -> (forall y, U y -> f y <= M) ->
  (forall y z, U y -> N k (Du y z) <= f y*N m z) ->
  average setT = volume%:E -> measure_restrict Leb U setT = area%:E ->
  is_measure_vector_integral average (partial_function_total (fun y : X => (u y : Y))) a ->
  0 <= b -> is_measure_subset_integral Leb U (real_total_integrand (fun y : X =>
    f y*real_power (N m (y-x)) (1-m%:R))) b%:E ->
  N k (u x-mean) <= (diam^+m/(m%:R*volume))*b.
Proof.
move=> dim diam0 volume0 open_U convex Ux measured_A inside diameter smooth borel_f
  f0 bound_f derivative mass_A mass_U integral b0 potential.
case: (eqVneq (u x-mean) 0)=> [zero|nonzero].
  rewrite zero inner_norm0.
  exact: (mulr_ge0 (divr_ge0 (exprn_ge0 m (ltW diam0)) (mulr_ge0 (ler0n R m) (ltW volume0))) b0).
pose e := inner_normalize (IP k) (u x-mean).
pose L := @regularity_inner_functional R (E k) (@euclidean_inner_product R k) (IP k) e.
have unit_e : N k e = 1 := inner_normalize_norm (IP k) nonzero.
have evaluation y : L y = euclidean_inner_product y e by [].
have bound_L y : `|L y| <= N k y.
  by rewrite evaluation; have h := inner_cauchy (IP k) y e; rewrite unit_e mulr1 in h.
have bounded : norm_bounded_linear (N k) abs L by exists 1; split=> // y; rewrite mul1r.
have smooth_scalar : is_norm_class_one_field (N m) abs setT (fun y => L (u y)) (fun y => hom_comp L (Du y)).
  constructor.
  - exact: (norm_class_zero_postcompose (hN k) (norm_class_one_zero smooth) bounded).
  - move=> y hy.
    have diff_y := @norm_class_one_differential R (E m) (E k) (N m) (N k) setT u Du smooth y hy.
    exact: (@norm_differential_postcompose R (E m) (E k) R^o (N m) (N k) abs (hN m) setT u y (Du y) L diff_y bounded).
  move=> y _ epsilon epsilon0.
  have [d [d0 local]] := @norm_class_one_continuity R (E m) (E k) (N m) (N k) setT u Du smooth y I epsilon epsilon0.
  exists d; split=> // z _ zd w.
  rewrite (linB (hom_eval_linear _)) !hom_compE -(linB (hom_linear L)) -[(Du (y+z) w-Du y w)](linB (hom_eval_linear _)).
  exact: (le_trans (bound_L _) (local z I zd w)).
have functional : is_continuous_real_functional (hN k) (hom_as_linear L).
  apply: (@bounded_real_functional_continuous R (E k) (N k) (hN k) (hom_as_linear L) 1 ler01).
  by move=> y; rewrite hom_as_linearE mul1r.
have integral_scalar : is_measure_integral average (real_total_integrand (fun y => L (u y))) (L a)%:E.
  apply: (measure_integral_graph_equivalent _ (integral.2 _ functional))=> y t.
  rewrite /partial_functional_evaluation /partial_function_postcompose /partial_function_total real_total_integrand_graph; split.
  - by move=> [z [<- <-]]; rewrite hom_as_linearE.
  by move=> <-; exists (u y); rewrite hom_as_linearE.
have h := @gt_7_16_measurable_subset_mean_potential R m U A x diam (fun y => L (u y))
  (fun y => hom_comp L (Du y)) f volume area (L a) b M dim diam0 volume0 open_U convex Ux
  measured_A inside diameter smooth_scalar borel_f f0 bound_f
  (fun y z hy => le_trans (bound_L (Du y z)) (derivative y z hy)) mass_A mass_U integral_scalar potential.
have Lmean : L mean = L a/volume by rewrite (linZ (hom_linear L)) /= mulrC.
rewrite -Lmean -(linB (hom_linear L)) in h.
have length : L (u x-mean) = N k (u x-mean).
  rewrite evaluation -{1}(inner_normalizeK (IP k) nonzero).
  rewrite (bilZl (inner_bilinear (IP k))) -/e.
  change (N k (u x-mean) * euclidean_inner_product e e = N k (u x-mean)).
  by rewrite (inner_normalize_square (IP k) nonzero) mulr1.
by rewrite length (ger0_norm (inner_norm_nonnegative (IP k) _)) in h.
Qed.

End InterpolationVectorMeanPotential.

Section InterpolationVectorWeakMean.
Variables (R : realType) (m k : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation X := (inner_metric_space (IP m)).
Local Notation Y := (real_norm_metric_space (inner_norm_real_norm (IP k))).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Variables (U A : set X) (u : X -> Y) (Du : X -> Hom X Y).
Variable f : X -> real_line_metric R.
Variable a : Y.
Variables (dmax volume_U volume_A M C : R).
Local Notation average := (measure_restrict Leb A).
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).
Local Notation c := (dmax^+m/(m%:R*volume_A)).
Local Notation q := ((m%:R:R)/(m%:R-1)).
Local Notation K := (m%:R*euclidean_unit_ball_volume R m).
Local Notation v x := (N k (u x-volume_A^-1*:a)).

Theorem menne_6_1_smooth_vector_weak_mean :
  (1 < m)%N -> 0 < dmax -> 0 < volume_A -> open U -> is_inner_convex U ->
  measure_measurable Leb A -> A `<=` U -> (forall x y, U x -> U y -> N m (y-x) <= dmax) ->
  is_norm_class_one_field (N m) (N k) setT u Du -> is_borel_function f -> (forall y, 0 <= f y) ->
  (forall y, U y -> f y <= C) -> (forall y z, U y -> N k (Du y z) <= f y*N m z) ->
  average setT = volume_A%:E -> mu setT=volume_U%:E ->
  is_measure_vector_integral average (partial_function_total u) a -> 0 <= M ->
  is_measure_integral mu (real_total_integrand f) M%:E ->
  forall t : R, 0 < t -> (mu [set x | ((2*c)*t < v x)%R] <= (K*real_power (M/t) q)%:E)%E.
Proof.
move=> dim dmax0 volume0 open_U convex measured_A inside diameter smooth borel_f
  f0 upper derivative area_A area_U mean M0 int_f.
have m0 := ltn_trans (ltn0Sn 0) dim.
have c0 : 0 < c by rewrite divr_gt0 ?exprn_gt0 ?mulr_gt0 ?ltr0n.
have borel_U := open_borel_set open_U.
have measured_U := @borel_regular_borel_measurable R X Leb measure_Leb
  (@euclidean_lebesgue_borel_regular R m) U borel_U.
have finite_U : (Leb U < +oo)%E.
  have h := area_U; by rewrite /measure_restrict setIT in h; rewrite h ltry.
have [near far] := @menne_6_1_convolution_measurable R m U f borel_U borel_f.
have length x : 0 <= v x := inner_norm_nonnegative (IP k) _.
move=> t t0; have eq : [set x : X | ((2*c)*t < v x)%R] =
    [set x : X | ((2*c)*t < `|v x|)%R].
  by apply/seteqP; split=> x; rewrite /mkset (ger0_norm (length x)).
rewrite eq.
apply: (@menne_6_1_weak_mean_potential R m U f (fun x => v x) c M
  dim c0 M0 f0 measured_U finite_U int_f (fun r _ => near r) (fun r x _ => far r x) _ t t0).
have on_U := @measure_restrict_almost_everywhere_set R X Leb measure_Leb U.
apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _ on_U)=> x Ux b integral_b.
rewrite (ger0_norm (length x)).
pose p y := f y*real_power (N m (x-y)) (1-m%:R).
have b0 : 0 <= b.
  have positive y : 0 <= p y := mulr_ge0 (f0 y) (real_power_nonnegative _ _).
  have [ip h] := @nonnegative_measurable_function_integral R X mu measure_mu _ integral_b.1
    (@real_total_nonnegative_almost R X mu measure_mu p positive).
  by rewrite (measure_integral_unique ip integral_b) lee_fin in h.
have same : p = (fun y : X => f y*real_power (N m (y-x)) (1-m%:R)).
  by apply: funext=> y; rewrite /p -[x-y]opprB inner_normN.
change (is_measure_integral mu (real_total_integrand p) b%:E) in integral_b.
rewrite same in integral_b.
have integral := (@restricted_integral_zero_extension_iff R X Leb measure_Leb U _ _ measured_U).1 integral_b.
exact: (@menne_6_1_smooth_vector_mean_potential R m k U A x u Du f a dmax volume_U volume_A b C
  m0 dmax0 volume0 open_U convex Ux measured_A inside (fun y Uy => diameter x y Ux Uy)
  smooth borel_f f0 upper derivative area_A area_U mean b0 integral).
Qed.

End InterpolationVectorWeakMean.
