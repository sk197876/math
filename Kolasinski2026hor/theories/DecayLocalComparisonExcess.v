(** Kolasiński, Lemma 9.14. Identify the local tilt and height
    excesses with the corresponding integrals against an ambient
    compact cut containing the full cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology MetricSubsetBackground
  MeasureUP MeasureBasic MeasureRestriction MeasureDensity MeasureSubsetIntegral RestrictedUpperIntegral
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension ExtendedRealOrderTopology
  MeasureIntegralGraphEquivalence MeasureBoundGraphEquivalence
  SummableRealFunctionUP TopologicalBorel ExtendedPositivePower RealPower RealPowerNaturalHausdorff.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestDistanceGradient.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalWeightRegularity AllardFiniteTangentProjector AllardLocalFirstVariation AllardFirstVariationFunctional.
From MK2 Require Import HeightCylinderGeometry DecayExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayLocalComparisonExcess.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation H := (Hom (E n) (E n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation GA := (projection_grassmann R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation onorm := (@euclidean_operator_norm R n n).
Variables (U : set (X n)) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variables (T : GA) (p : Hom (E n) (E k)) (A : set (X k)) (t : X k -> GA).
Variables (K M : set (X n)) (w : E k -> E n) (s : R).
Local Notation C r := (@mk2_closed_cylinder R n k T (0:X n) r r).
Local Notation Vc := (@allard_local_base_cut R n k U V K).
Local Notation mu := (local_varifold_weight V).
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation distance := (@federer1959_distance R n M).
Local Notation tangent := (@allard_finite_tangent_projector R n k M).
Local Notation tilt := (fun z : GB => (onorm ((set_val z.2 : H)-tangent (w (p z.1))))^+2).
Local Notation normalised := (@mk2_9_8_normalised_excess R).

Theorem mk2_9_14_local_cylinder_tilt_agreement :
  allard_local_varifold V -> compact K -> K `<=` U -> C (s/2) `<=` K ->
  (forall z, C (s/2) z -> A (p z) /\ tangent (w (p z)) = (set_val (t (p z)) : H)) ->
  @mk2_9_8_psi R k l U T (0:X n) (s/2) V p A t =
  normalised (s/2) k (measure_subset_upper_integral Vc (pi @^-1` C (s/2)) (real_total_integrand tilt)).
Proof.
move=> is_V compact_K K_U C_K chart.
have graph_domain : @mk2_9_8_graph_cylinder R k l U T (0:X n) (s/2) p A = C (s/2).
  apply/seteqP; split=> z; first by move=> [[_ Cz] _].
  by move=> Cz; split; [split; first exact: K_U z (C_K z Cz)|exact: (chart z Cz).1].
pose S := pi @^-1` C (s/2).
have S_K : S `<=` pi @^-1` K by move=> z hz; exact: C_K (pi z) hz.
have eq_measure := @allard_local_base_cut_density_agreement R n k U V K S
  (real_total_integrand tilt) is_V compact_K K_U S_K.
rewrite !measure_with_density_laws in eq_measure.
rewrite /mk2_9_8_psi graph_domain eq_measure /measure_subset_upper_integral.
congr (normalised (s/2) k _).
apply: measure_upper_integral_graph_equivalent=> z value.
rewrite !partial_function_zero_extension_graph !real_total_integrand_graph.
case: (pselect (C (s/2) z.1))=> hz.
- have reverse : (set_val (t (p z.1)) : H)-set_val z.2 = -((set_val z.2 : H)-tangent (w (p z.1))).
    by rewrite (chart z.1 hz).2 opprB.
  by rewrite reverse /euclidean_operator_norm (hom_operator_norm_opp (IP n) (IP n) (@coordinate_basisP R n)).
by split; case=> [[Az _]|outside]; [exfalso; exact: hz Az|right|exfalso; exact: hz Az|right].
Qed.

Theorem mk2_9_14_local_cylinder_height_agreement :
  allard_local_varifold V -> compact K -> K `<=` U -> C s `<=` K ->
  (forall z, C s z -> federer1959_unp M z /\ distance z \is a fin_num) ->
  @mk2_9_8_beta R k l U T (0:X n) s V M =
  normalised s k.+2 (measure_subset_upper_integral (varifold_weight Vc) (C s)
    (real_total_integrand (fun z => (fine (distance z))^+2))).
Proof.
move=> is_V compact_K K_U C_K near.
have domain : @mk2_9_8_nearest_cylinder R k l U T (0:X n) s M = C s.
  apply/seteqP; split=> z; first by move=> [[_ Cz] _].
  by move=> Cz; split; [split; first exact: K_U z (C_K z Cz)|exact: (near z Cz).1].
have weight_cut : varifold_weight Vc = measure_restrict mu K.
  apply: funext=> S; rewrite (@allard_local_base_cut_weight R n k U V K S).
  by rewrite /measure_restrict setIC.
have measure_mu := allard_local_weight_is_measure is_V.
have measured_K : measure_measurable mu K.
  exact: (@allard_local_weight_borel_measurable R n k U V K is_V
    (closed_borel_set (compact_closed (@metric_hausdorff R (X n)) compact_K))).
rewrite /mk2_9_8_beta domain weight_cut /measure_subset_upper_integral.
congr (normalised s k.+2 _).
rewrite (@restricted_upper_integral_zero_extension R (X n) mu measure_mu K _ measured_K).
apply: measure_upper_integral_graph_equivalent=> z a.
case: (pselect (C s z))=> hz.
- have inside := C_K z hz.
  rewrite (@partial_function_zero_extension_on (X n) (extended_real_line R) 0 K _ z a inside).
  rewrite !(@partial_function_zero_extension_on (X n) (extended_real_line R) 0 (C s) _ z a hz).
  rewrite real_total_integrand_graph.
  change (extended_positive_power (distance z) 2 = a <-> ((fine (distance z))^+2)%:E = a).
  have size := @federer1959_distance_fine_nonnegative R n M z.
  have square := @real_power_natural_exponent R (fine (distance z)) 2 size.
  have power_eq : extended_positive_power ((fine (distance z))%:E) 2 = ((fine (distance z))^+2)%:E.
    by rewrite /extended_positive_power square.
  have eq_distance := fineK (near z hz).2.
  by rewrite eq_distance in power_eq; rewrite power_eq.
rewrite (@partial_function_zero_extension_off (X n) (extended_real_line R) 0 (C s) _ z a hz).
case: (pselect (K z))=> inside.
- by rewrite (@partial_function_zero_extension_on (X n) (extended_real_line R) 0 K _ z a inside)
    (@partial_function_zero_extension_off (X n) (extended_real_line R) 0 (C s) _ z a hz).
by rewrite (@partial_function_zero_extension_off (X n) (extended_real_line R) 0 K _ z a inside).
Qed.

Theorem mk2_9_14_stationary_local_comparison_cut (G : set (X n)) :
  allard_local_varifold V -> compact K -> K `<=` U -> G `<=` interior K ->
  @allard_local_total_first_variation R n k U V U = 0%E -> is_stationary_in Vc G.
Proof.
move=> is_V compact_K K_U G_int stationary.
pose local := @allard_local_total_first_variation R n k U V.
have G_U : G `<=` U := subset_trans G_int (subset_trans (@interior_subset (X n) K) K_U).
have measure_local := allard_local_total_first_variation_is_measure is_V.
have zero_G : local G = 0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative measure_local) andbT.
  have upper := @measure_mono R (X n) local measure_local G U G_U.
  by move: upper; rewrite /local stationary.
rewrite /is_stationary_in.
by rewrite -(@allard_local_total_first_variationE R n k U V is_V K G compact_K K_U G_int).
Qed.

End DecayLocalComparisonExcess.
