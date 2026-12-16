(** O'Neil (1963), Lemma 1.5, equation (1.7), p. 133.
    The weighted clipped estimate applies uniformly to every
    translate of the second factor. The same constant bounds
    the maximal rearrangement of the clipped convolution. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import ExtendedRealOrderTopology MeasureUP MeasureBasic CountablyMeasurableUP MeasurableFunctionUP
  MeasureDensityUP MeasureDensity MeasureChangeOfDensity PartialDensityProduct
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureSubsetIntegral
  MeasureNonnegativeIntegral MeasureAlmostUP MeasureAlmostBasic RealTotalCharacteristicBounds
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci SummableRealFunctionUP
  LebesgueScalarMeasure.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage ConvolutionMaximalSupport
  ConvolutionWeightedLevels ConvolutionWeightedSubstitution ConvolutionWeightedTail RearrangedPositiveDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConvolutionClippedBound.
Variables (R : realType) (X Y : choiceType) (mu : set X -> \bar R) (eta : set Y -> \bar R).
Variables (f g : X -> R) (G : Y -> X -> R) (h : Y -> R) (t u C : R) (b : \bar R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation measure_Leb := (lebesgue_scalar_is_measure R).
Local Notation SF := (@oneil_1_2_rearrangement R X mu f).
Local Notation SG := (@oneil_1_2_rearrangement R X mu g).
Local Notation Avg g := (oneil_1_2_rearranged_average mu g t).
Local Notation density_value := (@oneil_1_5_positive_rearranged_density R X mu g).
Local Notation density := (partial_function_total (fun x : R => (density_value x : extended_real_line R))).
Local Notation nu := (measure_with_density Leb density).
Local Notation clip x := (Num.min u (f x)).
Local Notation clip_star x := (if 0 < x then Order.min u%:E (SF x) else 0%E).
Local Notation clips := (partial_function_total (fun x : R => (clip_star x : extended_real_line R))).
Local Notation wt y := (real_total_integrand (G y)).
Local Notation under := [set x : R | (t < x)%R].
Local Notation measured M v := (forall a, measure_measurable M [set x | a < `|v x|]).

Theorem oneil_1_5_clipped_convolution_sections :
  is_measure mu -> 0 < t -> 0 <= u -> (0 <= b)%E -> SF t=u%:E ->
  (forall x, 0 <= f x) -> measured mu f ->
  (forall a, 0 < a -> (oneil_1_2_distribution mu f a < +oo)%E) ->
  is_measure_measurable_function Leb density -> is_measure_measurable_function Leb clips ->
  measure_countably_measurable nu setT ->
  is_measure_subset_integral nu under (partial_function_total (fun x : R => (SF x : extended_real_line R))) b ->
  ((t*u)%:E*Avg g+b=C%:E)%E ->
  is_measure_measurable_function mu (real_total_integrand (fun x => clip x)) ->
  (forall y, (forall x, 0 <= G y x) /\ is_measure_measurable_function mu (wt y) /\
    measure_countably_measurable (measure_with_density mu (wt y)) setT /\ measured mu (G y) /\
    (forall a, oneil_1_2_distribution mu (G y) a=oneil_1_2_distribution mu g a) /\
    is_measure_integral mu (real_total_integrand (fun x => clip x*G y x)) (h y)%:E) ->
  forall y, `|h y| <= C.
Proof.
move=> measure_mu t0 u0 b0 quantile f0 levels_f finite_f
  measurable_density measurable_clips count_nu tail constant measured_clip translate.
have clip_integral := @oneil_1_5_clipped_weighted_tail R X X mu mu f g t u b
  t0 u0 quantile measurable_density b0 tail.
rewrite constant in clip_integral.
have density0 := @oneil_1_5_positive_rearranged_density_nonnegative R X mu g.
have transfer := (@measure_density_integral_iff R R Leb nu measure_Leb density clips
  (measure_with_density_laws Leb density) measurable_density density0 measurable_clips C%:E).1 clip_integral.
have weighted : is_measure_integral Leb (partial_function_total (fun x : R => ((clip_star x*SG x)%E : extended_real_line R))) C%:E.
  apply: (measure_integral_graph_equivalent _ transfer)=> x z.
  rewrite partial_density_product_graph.
  change ((exists a b, clip_star x=a /\ density_value x=b /\ (a*b)%E=z) <-> (clip_star x*SG x)%E=z).
  have same : (clip_star x*density_value x)%E=(clip_star x*SG x)%E.
    by rewrite /oneil_1_5_positive_rearranged_density; case: ifP=> _; rewrite ?mul0e.
  rewrite -same.
  by split=> [[a [b' [<- [<- hvalue]]]]|hvalue]; [exact: hvalue|exists (clip_star x),(density_value x)].
have cost := (@oneil_1_5_weighted_rearrangement_substitution R X X mu mu f g u C%:E measure_mu u0
  levels_f finite_f measurable_density measurable_clips count_nu).2 weighted.
move=> y.
have [G0 [measured_G [count_G [levels_G [distribution low]]]]] := translate y.
have measure_pos a : measure_measurable mu [set x | a < f x].
  have equal : [set x | a < f x]=[set x | a < `|f x|].
    by apply: funext=> x; rewrite /mkset (ger0_norm (f0 x)).
  by rewrite equal; exact: levels_f.
have same_distribution a : mu [set x | a < f x]=oneil_1_2_distribution mu f a.
  rewrite /oneil_1_2_distribution.
  by congr (mu _); apply: funext=> x; rewrite /mkset (ger0_norm (f0 x)).
have same_star : oneil_1_2_rearrangement mu (G y)=SG.
  apply: funext=> s; rewrite /oneil_1_2_rearrangement.
  have equal : [set a : R | 0 <= a /\ (s%:E <= oneil_1_2_distribution mu (G y) a)%E] =
      [set a : R | 0 <= a /\ (s%:E <= oneil_1_2_distribution mu g a)%E].
    by apply: funext=> a; rewrite /mkset distribution.
  by rewrite equal.
have same_average a : oneil_1_2_rearranged_average mu (G y) a=oneil_1_2_rearranged_average mu g a.
  by rewrite /oneil_1_2_rearranged_average same_star.
have cost_G : is_measure_integral Leb (partial_function_total (fun a : R =>
    ((if (0 < a < u)%R then mu [set x | (a < f x)%R]*oneil_1_2_rearranged_average mu (G y) (fine (mu [set x | (a < f x)%R]))
      else 0)%E : extended_real_line R))) C%:E.
  apply: (measure_integral_graph_equivalent _ cost)=> a z.
  by rewrite /partial_function_total /= same_distribution same_average.
have h_bound := @oneil_1_5_clipped_convolution_layer_bound R X mu f (G y) u (h y)%:E C%:E measure_mu
  u0 f0 G0 measured_G measured_clip count_G (fun a _ => measure_pos a)
  (fun a a0 => ltac:(rewrite same_distribution; exact: finite_f a a0)) levels_G low cost_G.
have h0 : 0 <= h y.
  have clip0 x : 0 <= clip x by rewrite le_min u0 (f0 x).
  have point := @real_total_nonnegative_almost R X mu measure_mu _
    (fun x => mulr_ge0 (clip0 x) (G0 x)).
  have positive := @nonnegative_measurable_function_integral R X mu measure_mu _ low.1 point.
  by have := positive.2; rewrite (measure_integral_unique positive.1 low) lee_fin.
by rewrite (ger0_norm h0); move: h_bound; rewrite lee_fin.
Qed.

Theorem oneil_1_5_clipped_convolution_bound :
  is_measure mu -> is_measure eta -> measure_countably_measurable eta setT ->
  0 < t -> 0 <= u -> 0 <= C -> (0 <= b)%E -> SF t=u%:E ->
  (forall x, 0 <= f x) -> measured mu f ->
  (forall a, 0 < a -> (oneil_1_2_distribution mu f a < +oo)%E) -> measured eta h ->
  is_measure_measurable_function Leb density -> is_measure_measurable_function Leb clips ->
  measure_countably_measurable nu setT ->
  is_measure_subset_integral nu under (partial_function_total (fun x : R => (SF x : extended_real_line R))) b ->
  ((t*u)%:E*Avg g+b=C%:E)%E ->
  is_measure_measurable_function mu (real_total_integrand (fun x => clip x)) ->
  (forall y, (forall x, 0 <= G y x) /\ is_measure_measurable_function mu (wt y) /\
    measure_countably_measurable (measure_with_density mu (wt y)) setT /\ measured mu (G y) /\
    (forall a, oneil_1_2_distribution mu (G y) a=oneil_1_2_distribution mu g a) /\
    is_measure_integral mu (real_total_integrand (fun x => clip x*G y x)) (h y)%:E) ->
  (oneil_1_2_rearranged_average eta h t <= C%:E)%E.
Proof.
move=> measure_mu measure_eta count_eta t0 u0 C0 b0 quantile f0 levels_f finite_f levels_h
  measurable_density measurable_clips count_nu tail constant measured_clip translate.
apply: (@oneil_1_4_maximal_rearrangement_bounded R Y eta h t C measure_eta count_eta levels_h t0 C0).
exact: (oneil_1_5_clipped_convolution_sections measure_mu t0 u0 b0 quantile f0 levels_f finite_f
  measurable_density measurable_clips count_nu tail constant measured_clip translate).
Qed.

End ConvolutionClippedBound.
