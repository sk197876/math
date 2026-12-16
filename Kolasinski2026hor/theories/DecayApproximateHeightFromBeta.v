(** Kolasiński, Lemma 10.7. The height integral defining beta
    is over the nearest-point cylinder. Restrict its bound to
    the ball about the base point and apply the graph estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  MetricClosedBalls RealMetricBackground NormMetricScaleContinuity BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct
  HausdorffMeasure TopologicalBorel BorelRegularMeasureUP BorelRegularRestriction
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness MeasureNonnegativeIntegral
  MeasureUpperIntegralMonotone MeasureSubsetIntegral RestrictedIntegralIdentity PartialZeroExtension
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci SummableRealFunctionUP
  RealTotalCharacteristicBounds ExtendedPositivePower RealPowerNaturalHausdorff.
From Allard Require Import AllardGrassmann.
From Federer1959 Require Import ReachDefinition DistanceLipschitz NearestDistanceGradient
  NearestPointDisplacements NearestPointContinuity.
From GT2001 Require Import PotentialRadialMeasurability.
From MK2 Require Import Section8LemmaSetting DecayExcess DecayApproximateHeightOnCarrier DecayApproximateHeightRate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayApproximateHeightFromBeta.
Variables (R : realType) (m l k : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (mu : set (X n) -> \bar R) (A M C : set (X n)) (v : X m -> X l) (s L Gamma : R).
Local Notation H := (@hausdorff_measure R (X n) m).
Local Notation B := (@metric_closed_ball R (X n) 0 s).
Local Notation D x := (N m x < 3*s/2).
Local Notation height z := (N l (q z-v (p z))).
Local Notation distance z := (fine (federer1959_distance M z)).
Local Notation square u := (real_total_integrand (fun z => (u z)^+2)).
Local Notation muB := (measure_restrict mu B).
Local Notation nu := (measure_restrict H (A `&` B)).
Local Notation dist2 := (partial_function_total (fun z : X n => extended_positive_power (federer1959_distance M z) 2)).
Local Notation integral_C := (measure_subset_upper_integral mu C dist2).
Local Notation normalise := (@mk2_9_8_normalised_excess R s m.+2).

Theorem mk2_10_7_height_from_beta :
  is_measure mu -> is_borel_regular_measure mu -> (mu B < +oo)%E ->
  measure_measurable H A -> (forall E, (H (A `&` E) <= mu E)%E) ->
  0 < s <= 1 -> 0 <= L -> 0 <= Gamma -> mk2_8_2_projections T p q ->
  closed M -> M !=set0 -> B `<=` C -> (integral_C < +oo)%E ->
  (normalise integral_C <= (Gamma*s^+k.+2)%:E)%E ->
  (forall x y, D x -> D y -> N l (v x-v y) <= L*N m (x-y)) ->
  (forall y, M y -> D (p y) -> q y = v (p y)) ->
  (forall z, B z -> federer1959_unp M z /\ D (p (federer1959_nearest_point M z))) ->
  is_measure_measurable_function nu (square (fun z : X n => height z)) ->
  exists t : R, is_measure_subset_integral H (A `&` B) (square (fun z : X n => height z)) t%:E /\
    t <= ((1+L)*Gamma)^+2*s^+(m+2*k.+1).
Proof.
move=> measure_mu regular_mu finite_B measured_A dominated /[dup] radius /andP[s0 _] L0 Gamma0 frame
  closed_M nonempty inside finite_C beta lipschitz graph nearest measured_height.
have measure_B := measure_restrict_is_measure measure_mu B.
have B_borel := closed_borel_set (@metric_closed_ball_closed R (X n) 0 s).
have regular_B := @borel_regular_restrict_borel R (X n) mu measure_mu regular_mu B B_borel.
have measured_B := @borel_regular_borel_measurable R (X n) mu measure_mu regular_mu B B_borel.
have d_continuous : continuous (fun z : X n => (distance z : real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R (X n) (real_line_metric R) _ 1 ler01)=> u w.
  rewrite real_line_metric_distanceE mul1r inner_metric_distanceE.
  exact: (@federer1959_4_8_1_distance_lipschitz R n M closed_M nonempty u w).
have d_borel := continuous_borel_function d_continuous.
have d_square_borel : is_borel_function (fun z : X n => ((distance z)^+2 : real_line_metric R)).
  have square_product : (fun z : X n => ((distance z)^+2 : real_line_metric R)) =
      (fun z : X n => (distance z*distance z : real_line_metric R)).
    by apply: funext=> z; rewrite expr2.
  rewrite square_product.
  exact: (@borel_finite_real_product R (X n) _ _ d_borel d_borel).
have measured_d := @gt_7_14_borel_integrand R (X n) muB measure_B regular_B _ d_square_borel.
have [h nonnegative] := @nonnegative_measurable_function_integral R (X n) muB measure_B _ measured_d
  (@real_total_nonnegative_almost R (X n) muB measure_B (fun z => (distance z)^+2) (fun z => sqr_ge0 (distance z))).
pose value := measure_lower_integral muB (square (fun z => distance z)).
have integral_B := (@restricted_integral_zero_extension_iff R (X n) mu measure_mu B _ value measured_B).1 h.
have distanceE z : federer1959_distance M z = (distance z)%:E.
  exact: esym (fineK (@federer1959_4_8_1_distance_finite R n M closed_M nonempty z)).
have squareE z : extended_positive_power (federer1959_distance M z) 2 = ((distance z)^+2)%:E.
  by rewrite distanceE /extended_positive_power
    (@real_power_natural_exponent R _ 2 (@federer1959_distance_fine_nonnegative R n M z)).
pose f := partial_function_zero_extension 0%E B (square (fun z => distance z)).
pose g := partial_function_zero_extension 0%E C dist2.
have comparison : measure_almost_everywhere mu (partial_extended_le_locus f g).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu))=> z _.
  case: (pselect (B z))=> on_B.
  - have on_C := inside z on_B.
    exists ((distance z)^+2)%:E, ((distance z)^+2)%:E; split.
    + by apply/partial_function_zero_extension_graph; left; split=> //; apply/real_total_integrand_graph.
    split; last exact: lexx _.
    by apply/partial_function_zero_extension_graph; left; split=> //; exact: squareE.
  case: (pselect (C z))=> on_C.
  - exists 0%E, ((distance z)^+2)%:E; split.
    + by apply/partial_function_zero_extension_graph; right.
    split; last by rewrite lee_fin sqr_ge0.
    by apply/partial_function_zero_extension_graph; left; split=> //; exact: squareE.
  exists 0%E, 0%E; split; first by apply/partial_function_zero_extension_graph; right.
  split; first by apply/partial_function_zero_extension_graph; right.
  exact: lexx _.
have cap := @measure_upper_integral_monotone R (X n) mu measure_mu f g comparison.
rewrite (measure_upper_integral_unique (measure_upper_integral_specification _ _) integral_B.2.1) in cap.
have value_finite : value \is a fin_num.
  rewrite (ge0_fin_numE nonnegative); exact: le_lt_trans cap finite_C.
pose w := fine value.
have valueE : w%:E = value := fineK value_finite.
have w0 : 0 <= w by rewrite -lee_fin valueE.
have scale0 : (0 <= (s^-m.+2)%:E)%E by rewrite lee_fin invr_ge0 exprn_ge0 ?ltW.
have scaled_cap := lee_wpmul2l scale0 cap.
have weight := @extended_positive_power_monotone R _ _ (1/2) (mule_ge0 scale0 nonnegative)
  scaled_cap ltac:(by rewrite divr_gt0 ?ltr0n).
have beta_B : (normalise w%:E <= (Gamma*s^+k.+2)%:E)%E.
  rewrite valueE; exact: le_trans weight beta.
have [t [height_B /andP[_ height_cap]]] := @mk2_10_7_vertical_height_on_carrier R m l T p q mu A M v
  (fun z => distance z) s L w measure_mu regular_mu finite_B measured_A dominated s0 L0 frame lipschitz graph
  (fun z hz => conj (nearest z hz).1 (conj (nearest z hz).2 (distanceE z))) measured_height
  ltac:(by rewrite valueE).
exists t; split; first exact height_B.
exact: (@mk2_10_7_dyadic_height_rate R m k s L Gamma w t radius L0 Gamma0 w0 beta_B height_cap).
Qed.

End DecayApproximateHeightFromBeta.
