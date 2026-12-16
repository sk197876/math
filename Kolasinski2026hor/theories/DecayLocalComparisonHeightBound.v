(** Kolasiński, Theorem 9.25. Bound the height excess defined in
    9.8 using the distance and mass bounds on the actual cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricClosedBalls EuclideanBallVolume ExtendedPositivePower RealPower RealPowerContinuity RealPowerHalfNatural
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureBoundGraphEquivalence
  MeasureUpperIntegralNonnegative PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialExtendedOrderLoci
  SummableRealFunctionUP TopologicalBorel BorelRegularMeasureUP.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalWeightRegularity AllardCompactnessStatement.
From MK2 Require Import HeightCylinderGeometry DecayExcess DecayHeightUniformBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayLocalComparisonHeightBound.
Variables (R : realType) (m l Q : nat).
Local Notation n := (m+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (W : set X) (V : set (@metric_subset R GB (pi @^-1` W)) -> \bar R) (T : GA).
Variables (M : set X) (s : R).
Local Notation C := (@mk2_closed_cylinder R n m T (0:X) s s).
Local Notation mu := (local_varifold_weight V).
Local Notation distance := (@federer1959_distance R n M).
Local Notation unp := (@federer1959_unp R n M).
Local Notation val z := (fine (distance z)).
Local Notation integral := (measure_subset_upper_integral mu C (real_total_integrand (fun z => (val z)^+2))).
Local Notation beta := (@mk2_9_8_beta R m l W T (0:X) s V M).
Local Notation omega := (@euclidean_unit_ball_volume R m).

Theorem mk2_9_25_uniform_height_of_local_comparison :
  0 < s -> allard_local_varifold V -> C `<=` W ->
  (forall z, C z -> unp z /\ (0 <= distance z <= (17*s/16)%:E)%E) ->
  (mu C <= (2*Q%:R*omega*(4*s)^+m)%:E)%E ->
  beta \is a fin_num /\ fine beta <= (17/16)*Num.sqrt (2*Q%:R*omega*4^+m).
Proof.
move=> s0 is_V inside near mass_bound.
have mu_measure := allard_local_weight_is_measure is_V.
have compact_C := @mk2_closed_cylinder_compact R n m T (0:X) s s.
have closed_C := compact_closed (@metric_hausdorff R X) compact_C.
have measured_C := @allard_local_weight_borel_measurable R n m W V C is_V (closed_borel_set closed_C).
have domain : @mk2_9_8_nearest_cylinder R m l W T (0:X) s M = C.
  apply/seteqP; split; first by move=> z [[_ Cz] _].
  by move=> z Cz; split; [split; first exact: inside z Cz|exact: (near z Cz).1].
have finite_dist z : C z -> distance z \is a fin_num.
  move=> Cz; have /andP[d0 dmax] := (near z Cz).2.
  by rewrite (ge0_fin_numE d0); exact: le_lt_trans dmax (ltry _).
have cap z : C z -> 0 <= val z <= (17/16)*s.
  move=> Cz; have cap := (near z Cz).2.
  have distance_value : distance z = (val z)%:E := esym (fineK (finite_dist z Cz)).
  have regroup : (17:R)*s/16 = (17/16)*s by ring.
  by rewrite regroup distance_value !lee_fin in cap.
have [finite bound] := @mk2_9_25_uniform_comparison_height R X m Q mu C (fun z => val z) s
  s0 mu_measure measured_C cap mass_bound.
have equal : beta = @mk2_9_8_normalised_excess R s m.+2 integral.
  rewrite /mk2_9_8_beta domain.
  congr (@mk2_9_8_normalised_excess R s m.+2 _).
  rewrite /measure_subset_upper_integral.
  apply: measure_upper_integral_graph_equivalent=> z value.
  case: (pselect (C z))=> on_cyl.
  - rewrite !(partial_function_zero_extension_on _ _ _ on_cyl) !real_total_integrand_graph.
    change (extended_positive_power (distance z) 2 = value <-> ((val z)^+2)%:E = value).
    by rewrite -{1}(fineK (finite_dist z on_cyl)) /extended_positive_power real_power_two ?(andP (cap z on_cyl)).1.
  by rewrite !(partial_function_zero_extension_off _ _ _ on_cyl).
have I0 : (0 <= integral)%E.
  rewrite /measure_subset_upper_integral.
  apply: (@measure_upper_integral_nonnegative R X mu mu_measure _).
  apply: (@measure_almost_everywhere_mono R X mu mu_measure setT _ _ (measure_almost_everywhere_true mu_measure))=> z _.
  case: (pselect (C z))=> on_cyl.
  - exists ((val z)^+2)%:E; split; last by rewrite lee_fin sqr_ge0.
    by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
  by exists 0%E; split; [rewrite partial_function_zero_extension_off|].
have e0 : 0 <= fine integral := fine_ge0 I0.
have scale0 : 0 <= s^-m.+2 by rewrite invr_ge0 exprn_ge0 ?ltW.
have nonneg : 0 <= s^-m.+2*fine integral := mulr_ge0 scale0 e0.
have root : real_power (s^-m.+2*fine integral) (1/2) = Num.sqrt (s^-m.+2*fine integral).
  case: (ltP 0 (s^-m.+2*fine integral))=> above; first exact: real_power_positive_square_root above.
  by rewrite (le_anti (andb_true_intro (conj above nonneg))) real_power_zero_base ?sqrtr0 // divf_neq0 ?oner_eq0 ?pnatr_eq0.
have value : beta = (Num.sqrt (s^-m.+2*fine integral))%:E.
  by rewrite equal /mk2_9_8_normalised_excess -(fineK finite) -EFinM /extended_positive_power root.
rewrite value; split; first by [].
by rewrite [s^-m.+2*fine integral]mulrC.
Qed.

End DecayLocalComparisonHeightBound.
