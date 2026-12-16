(** Menne (2010), proof of 3.2, p. 380.
    Vanishing tilt on the normalised sequence gives
    the fixed plane almost everywhere on the open
    region of the weak limit. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal topology normedtype sequences lra.
From Federer Require Import EuclideanInnerProduct InnerMetric CompactSupportFunctionUP
  CompactSupportFunctionLattice CompactOpenContentUP RadonPositiveCompactOpenContent
  CountableOrderIntervals RealMetricBackground MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison MeasureSubsetIntegral MonotoneDaniellIntegralUP
  SummableRealFunctionUP PartialFunctionUP PartialZeroExtension ExtendedRealBoundsUP ExtendedRealReciprocalBounds
  MetricPairDistance NormMetricScaleContinuity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardExtendedLimits AllardImageVarifoldMaps
  AllardFirstVariationFunctional AllardFirstVariationLowerLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakLimitFlatPlanes.
Variables (R : realType) (k n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation KC := (@compactly_supported_continuous_functions R GB).
Variable T : projection_grassmann R n k.
Local Notation tilt := (fun z : GB => mdist T z.2).

Lemma menne_ambient_tilt_continuous : continuous (fun z : GB => (tilt z : real_line_metric R)).
Proof.
have continuous_distance : continuous (fun S : projection_grassmann R n k => (mdist T S : real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R _ (real_line_metric R) _ 1 ler01)=> S U.
  rewrite real_line_metric_distanceE mul1r.
  by have h := metric_pair_distance_change_bound T S T U; rewrite mdistxx add0r in h.
move=> z; exact: continuous_comp (@grassmann_bundle_plane_continuous R n k z) (continuous_distance z.2).
Qed.

Lemma menne_ambient_tilt_product_compact f : KC f -> KC (fun z => f z*tilt z).
Proof.
have continuous_tilt := menne_ambient_tilt_continuous.
move=> compact_f; split.
- move=> z; exact: (@continuousM R GB f tilt z (compact_f.1 z) (continuous_tilt z)).
- by apply: (@compact_support_unary_operation R GB f (fun z => f z*tilt z) compact_f.2)=> z ->; rewrite mul0r.
Qed.

Theorem menne_weak_limit_flat_planes_from_tests (V_ : nat -> set GB -> \bar R) (V : set GB -> \bar R)
    (G : set X) (b : nat -> R) :
  is_varifold V -> open G ->
  (forall f : GB -> R, KC f -> (fun j => radon_value (V_ j) f) @ \oo --> radon_value V f) ->
  (fun j => (b j : R^o)) @ \oo --> 0 ->
  (forall j f, is_compact_open_test_function (pi @^-1` G) f ->
    radon_value (V_ j) (fun z => f z * tilt z) <= b j) ->
  measure_almost_everywhere_on V (pi @^-1` G) [set z : GB | z.2 = T].
Proof.
move=> is_V open_G converges b_zero tilt_bound.
pose A := pi @^-1` G.
have measure_V := varifold_measure is_V.
have radon_V := varifold_radon is_V.
have open_A : open A := (continuousP pi).1 (@grassmann_bundle_point_continuous R n k) G open_G.
have continuous_tilt := menne_ambient_tilt_continuous.
have product_compact f := @menne_ambient_tilt_product_compact f.
have test_off (B : set GB) (f : GB -> R) :
    is_compact_open_test_function B f -> forall z, ~ B z -> f z = 0.
  move=> test_f z outside; apply: real_function_zero_off_support=> h; exact: outside (test_f.2.2 z h).
have vanishing f : is_compact_open_test_function A f -> radon_value V (fun z => f z*tilt z) = 0.
  move=> test_f.
  pose g z := f z*tilt z.
  have compact_g := product_compact f test_f.1.
  have hnonnegative z : 0 <= g z := mulr_ge0 (andP (test_f.2.1 z)).1 (mdist_ge0 _ _).
  have value_nonnegative := radon_value_nonnegative measure_V radon_V compact_g hnonnegative.
  have upper j : radon_value (V_ j) g <= b j := tilt_bound j f test_f.
  have v0 : radon_value V g <= 0.
    case: (lerP (radon_value V g) 0)=> // positive.
    pose e := radon_value V g/2.
    have positive_e : 0 < e by rewrite /e divr_gt0 ?ltr0n.
    have small_e : e < radon_value V g by rewrite /e ltr_pdivrMr ?ltr0n //; lra.
    have eventually_lt := real_cvg_eventually_lt b_zero positive_e.
    have eventually_gt := real_cvg_eventually_gt (converges g compact_g) small_e.
    have both : \forall j \near \oo, b j < e /\ e < radon_value (V_ j) g.
      near=> j; split; by near: j.
    have [j [lo hi]] := @filter_ex _ _ _ _ both.
    by move: (lt_le_trans (lt_trans lo hi) (upper j)); rewrite ltxx.
  by apply/le_anti/andP; split.
have level_null e : 0 < e -> V (A `&` [set z | e < tilt z]) = 0%E.
  move=> e_pos.
  pose B := A `&` [set z : GB | e < tilt z].
  have open_B : open B := openI open_A ((continuousP _).1 continuous_tilt _ (order_strict_upper_ray_open (e : real_line_metric R))).
  have content := @radon_positive_compact_open_content R GB V measure_V radon_V
    (radon_value V) (@grassmann_bundle_locally_compact R n k)
    (fun f hf => radon_value_integral measure_V radon_V hf.1) B open_B.
  apply/eqP; rewrite eq_le (measure_nonnegative measure_V) andbT.
  apply: (extended_real_supremum_least content)=> _ [f [test_f ->]].
  have test_A : is_compact_open_test_function A f.
    split; first exact: test_f.1.
    split; first exact: test_f.2.1.
    by move=> z /test_f.2.2 [hz _].
  have zero := vanishing f test_A.
  have Daniell := radon_value_daniell measure_V radon_V.
  have comp := @monotone_daniell_integral_monotone R GB KC (radon_value V) Daniell
    (fun z => e*f z) (fun z => f z*tilt z) (compactly_supported_real_scale e test_f.1)
    (product_compact f test_f.1).
  have pointwise z : e*f z <= f z*tilt z.
    case: (pselect (B z))=> hz; last by rewrite (@test_off B f test_f z hz) mulr0 mul0r.
    rewrite (mulrC e (f z)).
    exact: (ler_wpM2l (andP (test_f.2.1 z)).1 (ltW hz.2)).
  have estimate := comp pointwise.
  rewrite (radon_value_scale e measure_V radon_V test_f.1) zero in estimate.
  have scaled_zero : e * radon_value V f <= e * 0 by rewrite mulr0.
  by rewrite lee_fin; move: scaled_zero; rewrite (ler_pM2l e_pos).
pose bad j := A `&` [set z : GB | (j.+1%:R)^-1 < tilt z].
have null_bad j : V (bad j) = 0%E by apply: level_null; rewrite invr_gt0 ltr0n.
have null_union := @measure_null_countable_union R GB nat V measure_V setT bad
  (countableP _) (fun j _ => null_bad j).
apply: (measure_null_subset measure_V _ null_union).
move=> z [hzA unequal].
have positive_tilt : 0 < tilt z.
  by rewrite mdist_gt0; apply/eqP=> eq; apply: unequal; symmetry.
have [j hj] := positive_reciprocal_nat_small positive_tilt.
exists j; first exact: Logic.I.
by split.
Unshelve. all: end_near.
Qed.

Theorem menne_weak_limit_flat_planes (V_ : nat -> set GB -> \bar R) (V : set GB -> \bar R)
    (G : set X) (b : nat -> R) :
  (forall j, is_varifold (V_ j)) -> is_varifold V -> open G ->
  (forall f : GB -> R, KC f -> (fun j => radon_value (V_ j) f) @ \oo --> radon_value V f) ->
  (fun j => (b j : R^o)) @ \oo --> 0 ->
  (forall j, is_measure_subset_integral (V_ j) (pi @^-1` G) (real_total_integrand tilt) (b j)%:E) ->
  measure_almost_everywhere_on V (pi @^-1` G) [set z : GB | z.2 = T].
Proof.
move=> is_V_ is_V open_G converges b_zero tilt_bound.
apply: (@menne_weak_limit_flat_planes_from_tests V_ V G b is_V open_G converges b_zero)=> j f test_f.
pose A := pi @^-1` G.
pose g z := f z * tilt z.
have compact_g : KC g := menne_ambient_tilt_product_compact test_f.1.
have test_off z : ~ A z -> f z = 0.
  move=> outside; apply: real_function_zero_off_support=> h; exact: outside (test_f.2.2 z h).
have measure_j := varifold_measure (is_V_ j).
have integral_g := @radon_value_integral R GB (V_ j) measure_j (varifold_radon (is_V_ j)) g compact_g.
have order_bound : ((radon_value (V_ j) g)%:E <= (b j)%:E)%E.
  apply: (@measure_integral_monotone R GB (V_ j) measure_j _ _ _ _ integral_g (tilt_bound j)).
  apply: (measure_almost_everywhere_mono measure_j _ (measure_almost_everywhere_true measure_j))=> z _.
  case: (pselect (A z))=> hz.
  + exists (g z)%:E, (tilt z)%:E; split.
    { exact: (proj2 (@real_total_integrand_graph R GB g z (g z)%:E) erefl). }
    split.
    * apply/partial_function_zero_extension_graph; left; split; first exact: hz.
      exact: (proj2 (@real_total_integrand_graph R GB tilt z (tilt z)%:E) erefl).
    * rewrite lee_fin.
      change (f z*tilt z <= tilt z).
      rewrite -[leRHS]mul1r.
      exact: (ler_wpM2r (mdist_ge0 T z.2) (andP (test_f.2.1 z)).2).
  + exists (g z)%:E, 0%E; split.
    { exact: (proj2 (@real_total_integrand_graph R GB g z (g z)%:E) erefl). }
    split.
    * by apply/partial_function_zero_extension_graph; right.
    * by rewrite /g (@test_off z hz) mul0r.
by move: order_bound; rewrite lee_fin.
Qed.

End WeakLimitFlatPlanes.

Theorem menne_weak_limit_stationary (R : realType) (k n : nat)
    (V_ : nat -> set (grassmann_bundle R n k) -> \bar R)
    (V : set (grassmann_bundle R n k) -> \bar R)
    (G : set (inner_metric_space (@euclidean_inner_productP R n))) (b : nat -> R) :
  is_varifold V -> open G ->
  (forall f : grassmann_bundle R n k -> R, compactly_supported_continuous_functions f ->
    (fun j => radon_value (V_ j) f) @ \oo --> radon_value V f) ->
  (fun j => (b j : R^o)) @ \oo --> 0 ->
  (\forall j \near \oo, (total_first_variation (V_ j) G <= (b j)%:E)%E) ->
  is_stationary_in V G.
Proof.
move=> is_V open_G converges b_zero eventual_bound.
pose u j := total_first_variation (V_ j) G.
have upper : (limn_einf u <= 0)%E.
  apply: ereal_le_real_approx=> c below.
  rewrite lee_fin; case: (lerP c 0)=> // c_pos.
  have eventually_above := limn_einf_gt below.
  have eventually_below := real_cvg_eventually_lt b_zero c_pos.
  have impossible : \forall j \near \oo, False.
    near=> j.
    have lower_j : (c%:E < u j)%E by near: j.
    have upper_j : (u j <= (b j)%:E)%E by near: j.
    have small_j : b j < c by near: j.
    by move: (lt_le_trans lower_j upper_j); rewrite lte_fin ltNge (ltW small_j).
  by have [j bad] := @filter_ex _ _ _ _ impossible.
have limit_upper := le_trans (@allard_4_11 R n k V_ V G converges open_G) upper.
rewrite /is_stationary_in; apply/eqP.
by rewrite eq_le limit_upper (measure_nonnegative (total_first_variation_is_measure is_V)).
Unshelve. all: end_near.
Qed.
