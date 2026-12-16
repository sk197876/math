(** Menne (2012), Lemma 7.8, p. 42. After contracting the zero
    extension into a smaller ball, a positive regularization gives
    compact tests and preserves the bound on the gradient field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerNormInequalities InnerMetric InnerNormTopologyAdapters
  HilbertFormCompactness RealNormUP NormMetric NormRegularity NormRegularityOperations NormOpenDomainLaws NormDifferentialUP
  MetricClosedBalls EuclideanNormClosedBalls EuclideanLebesgueDimensions EuclideanDistributionMeasureContext EuclideanAdditiveGroup
  EuclideanLebesgueTranslation EuclideanReflectionTranslation MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasurePushforward MeasureIntegralUP SummableRealFunctionUP CurrentMapDifferential EllipticSystemForms
  SmoothingConvolutionUP NormedSmoothingSubstitution
  CompactConvolutionSupport UnitKernelVectorAlmostBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointSmoothingBounds.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation XT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (a : X) (r0 r eps M : R).
Local Notation U := ([set x : X | NX (x-a) < r]).
Local Notation K := ([set x : X | NX (x-a) <= r0]).
Local Notation C := ([set x : X | NX (x-a) <= r0+eps]).
Variables (w : X -> R) (u theta : X -> Y) (Du Dtheta : X -> H).
Local Notation D := (@current_map_differential R m k).

Lemma menne_7_8_smoothing_is_test :
  r0+eps < r ->
  (forall z, eps < NX z -> w z = 0) ->
  (forall z, ~ K z -> u z = 0) ->
  is_smoothing_convolution GY w u theta ->
  norm_class_all_orders GX GY setT theta ->
  is_elliptic_system_test U theta.
Proof.
move=> hr hWoff hUoff hConv hSmooth.
have hTK x z : K z -> NX (x-z) <= eps -> C x.
  move=> hz hx.
  have he : x-a = (x-z)+(z-a) by rewrite addrA subrK.
  change (NX (x-a) <= r0+eps).
  rewrite he [r0+eps]addrC.
  exact: le_trans (inner_norm_triangle hX (x-z) (z-a)) (lerD hx hz).
have hOff : forall x, ~ C x -> theta x = 0.
  exact: (@compact_convolution_support_bound R X Y NX (inner_norm hY) GY Leb hLeb
    K C eps w u theta hWoff hTK hUoff hConv).
have hK : @compact T C.
  have he : (C : set XT) = metric_closed_ball (a : XT) (r0+eps).
    by apply/seteqP; split=> x; rewrite /metric_closed_ball /=
      (metric_sym (a : XT) x) real_norm_metric_distanceE.
  have hc : @compact XT C by rewrite he; exact: euclidean_norm_closed_ball_compact.
  have ht := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hc.
  change (@compact T ((fun x : X => x) @` C)) in ht.
  by rewrite image_id in ht.
have hCU : C `<=` U by move=> x hx; exact: le_lt_trans hx hr.
split.
- have hInterior : forall x, U x -> norm_domain_interior NX U x.
    exact: (@norm_open_ball_domain_interior R X NX GX a r).
  move=> j; exact: (@norm_class_open_restriction R X Y NX (inner_norm hY) GX GY setT U theta j
    (fun _ _ => Logic.I) hInterior (hSmooth j)).
by exists C; split=> //; split.
Qed.

Theorem menne_7_8_contracted_smoothing_tests :
  r0+eps < r ->
  (forall z, eps < NX z -> w z = 0) ->
  (forall z, ~ K z -> u z = 0) ->
  is_smoothing_convolution GY w u theta ->
  norm_class_all_orders GX GY setT theta ->
  (forall z, 0 <= w z) ->
  is_measure_integral Leb (real_total_integrand w) (1:R)%:E ->
  is_smoothing_convolution GH w Du Dtheta ->
  (forall x, U x -> D U theta x = Dtheta x) ->
  measure_almost_everywhere Leb [set x | NH (Du x) <= M] ->
  is_elliptic_system_test U theta /\
  forall x, U x -> NH (D U theta x) <= M.
Proof.
move=> hr hWoff hUoff hConv hSmooth hNonneg hMass hConvD hD hBound.
split; first exact: menne_7_8_smoothing_is_test hr hWoff hUoff hConv hSmooth.
move=> x hx; rewrite (@hD x hx).
have hA : measure_almost_everywhere Leb [set z | NH (Du (x-z)) <= M].
  have hp : measure_almost_everywhere (measure_pushforward (fun z : X => x-z) Leb)
      [set y | NH (Du y) <= M] by rewrite euclidean_reflection_translation_measure.
  exact: hp.
have hInt := @normed_smoothing_convolution_alternate_integral R m H NH GH w Du Dtheta hConvD x.
apply: (@unit_weight_vector_almost_bound R X H NH GH Leb hLeb w
  (fun z => Du (x-z)) (Dtheta x) M hNonneg hMass hInt).
by apply: (measure_almost_everywhere_mono hLeb _ hA)=> z hz _.
Qed.
End AdjointSmoothingBounds.
