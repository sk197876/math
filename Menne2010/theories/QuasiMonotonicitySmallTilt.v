(** Menne (2010), proof of Lemma 3.9, p. 384.
    A plane with small tilt on a closed ball carrying nearly
    all the mass has small tilt on the whole open ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  CoveringFamilyUP MetricClosedBalls MetricSubsetBackground MetricDiameter CompactMetricBounded CompactSetDistanceProfile
  CompactMaximum RealMetricBackground MetricPairDistance NormMetricScaleContinuity
  MeasureUP MeasureBasic MeasureSplit MeasurePushforward MeasureDensity
  MeasureDensityUP MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness MeasureUpperIntegralMonotone
  MeasureSubsetIntegral MeasureSubsetConstantIntegral MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension SummableRealFunctionUP
  PartialExtendedOrderLoci RadonMeasureUP RadonCompactApproximation TopologicalBorel ContinuousBorelPreimages
  RadonBorelRegularity BorelRegularMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardLocalVarifolds
  AllardLocalVarifoldSimilarity AllardLocalFiniteAmbient AllardCompactnessStatement.
From Menne2010 Require Import MultilayerStatements ConeLowerBoundProof.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section QuasiMonotonicitySmallTilt.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation G := (projection_grassmann R m k.+1).
Local Notation GB := (grassmann_bundle R m k.+1).
Local Notation pi := (@grassmann_bundle_point R m k.+1).
Variables (a : X) (r : R).
Local Notation O := (@metric_open_ball R X a).
Local Notation K := (@metric_closed_ball R X a).
Local Notation U := (O r).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).

Lemma menne_3_9_grassmann_diameter : exists D : R, 0 <= D /\ forall S T : G, mdist S T <= D.
Proof.
have [T0 _] := @projection_grassmann_point R m k.+1 (leq_addr l k.+1).
have included : @setT G !=set0 by exists T0.
have compact_T := @projection_grassmann_compact R m k.+1.
pose A : compact_metric_set G := exist _ setT (mem_set (conj compact_T included)).
have [D [D0 bound]] := compact_metric_set_ball_bound A T0.
exists (D+D); split; first exact: addr_ge0 (ltW D0) (ltW D0).
move=> S T; exact: metric_closed_ball_diameter_bound (bound S I) (bound T I).
Qed.

Lemma menne_3_9_tilt_mass_bound (V : set L -> \bar R) (T : G) (A : set X) (D : R) :
  allard_local_varifold V -> (V setT < +oo)%E -> borel_set A -> 0 <= D ->
  (forall S, mdist T S <= D) ->
  (menne_local_tilt T V A <= D%:E * local_varifold_weight V A)%E.
Proof.
move=> is_V finite_V borel_A D0 bounded.
pose W := @allard_local_to_ambient R m k.+1 U V.
have is_W := @allard_finite_local_to_ambient_varifold R m k.+1 U V
  (@metric_open_ball_open R X a r) is_V finite_V.
have measure_W := varifold_measure is_W.
have measurable : measure_measurable W (pi @^-1` A).
  exact: (borel_regular_borel_measurable measure_W (radon_borel_regular measure_W (varifold_radon is_W))
    (continuous_borel_preimage (@grassmann_bundle_point_continuous R m k.+1) borel_A)).
have bound_I := @measure_nonnegative_constant_subset_integral R GB W (pi @^-1` A) D%:E
  measure_W measurable (ltac:(by rewrite lee_fin)).
have integral := measure_upper_integral_unique bound_I.2.1
  (measure_upper_integral_specification W (partial_function_zero_extension 0%E (pi @^-1` A)
    (partial_function_total (fun _ : GB => (D%:E : \bar R))))).
rewrite /menne_local_tilt /menne_tilt_measure /local_varifold_weight /varifold_weight /measure_pushforward -/W
  (measure_with_density_laws W) /measure_subset_upper_integral integral.
apply: (measure_upper_integral_monotone measure_W).
apply: (measure_almost_everywhere_mono measure_W _ (measure_almost_everywhere_true measure_W))=> z _.
case: (pselect ((pi @^-1` A) z))=> on_A.
- exists (menne_tilt_weight T z)%:E, D%:E; split.
  + by apply/partial_function_zero_extension_graph; left; split=> //; exact/real_total_integrand_graph.
  + split.
    * by apply/partial_function_zero_extension_graph; left.
    * by rewrite lee_fin menne_tilt_weightE.
- exists 0%E, 0%E; split; first by apply/partial_function_zero_extension_graph; right.
  by split; first by apply/partial_function_zero_extension_graph; right.
Qed.

Theorem menne_3_9_ball_tilt_bound (D : R) :
  0 <= D -> (forall S T : G, mdist S T <= D) ->
  forall (V : set L -> \bar R) (epsilon M : R),
    0 < r -> allard_local_varifold V -> 0 < epsilon -> (local_varifold_weight V U <= M%:E)%E ->
    (forall rho, 0 < rho < r -> exists T : G,
      (menne_local_tilt T V (K rho) <= epsilon%:E * local_varifold_weight V (K rho))%E) ->
    exists T : G, (menne_local_tilt T V U <= (epsilon*(M+D*r^+k.+1))%:E)%E.
Proof.
move=> D0 diameter V epsilon M r0 is_V eps0 mass closed_ball_tilt.
pose W := @allard_local_to_ambient R m k.+1 U V.
pose mu := @local_varifold_weight R m k.+1 U V.
have open_U := @metric_open_ball_open R X a r.
have total : mu U = V setT.
  rewrite /mu /local_varifold_weight varifold_weightE /allard_local_to_ambient /measure_pushforward.
  congr (V _); apply/seteqP; split=> // z _; exact: set_valP z.
have finite_U : (mu U < +oo)%E := le_lt_trans mass (ltry _).
have finite_V : (V setT < +oo)%E by rewrite -total.
have is_W := @allard_finite_local_to_ambient_varifold R m k.+1 U V open_U is_V finite_V.
have [measure_mu radon_mu] := allard_3_1 is_W.
have measured_U := radon_open_measurable radon_mu open_U.
have tolerance0 : 0 < epsilon*r^+k.+1 := mulr_gt0 eps0 (exprn_gt0 k.+1 r0).
have [C [compact_C [C_U tail_C]]] := @radon_compact_approximation R X mu measure_mu radon_mu U (epsilon*r^+k.+1)
  measured_U finite_U tolerance0.
have radius : exists rho, 0 < rho < r /\ C `<=` K rho.
  case: (pselect (C !=set0))=> nonempty_C; last first.
    exists (r/2); split; first by apply/andP; split; lra.
    by move=> x Cx; exfalso; apply: nonempty_C; exists x.
  have continuous_dist : continuous (fun x : X => (mdist a x : R^o)).
    apply: (@metric_fixed_lipschitz_continuous R X (real_line_metric R) _ 1 ler01)=> x y.
    rewrite real_line_metric_distanceE mul1r.
    by have h := metric_pair_distance_change_bound a x a y; rewrite mdistxx add0r in h.
  have [x [Cx maximum]] := continuous_compact_maximum nonempty_C compact_C continuous_dist.
  have x_lt : mdist a x < r := C_U x Cx.
  have x0 := mdist_ge0 a x.
  exists ((r+mdist a x)/2); split; first by apply/andP; split; lra.
  move=> z Cz; apply: le_trans (maximum z Cz) _; lra.
have [rho [range C_K]] := radius.
have K_U : K rho `<=` U by move=> x near; exact: le_lt_trans near (andP range).2.
have [T tilt_K] := closed_ball_tilt rho range.
have tail_K : (mu (U `\` K rho) <= (epsilon*r^+k.+1)%:E)%E.
  have subset : U `\` K rho `<=` U `\` C.
    by move=> x [Ux outside]; split=> // Cx; exact: outside (C_K x Cx).
  exact: (le_trans (@measure_mono R X mu measure_mu (U `\` K rho) (U `\` C) subset) (ltW tail_C)).
have borel_tail : borel_set (U `\` K rho).
  exact: borel_set_difference (open_borel_set open_U) (closed_borel_set (@metric_closed_ball_closed R X a rho)).
have tilt_tail := @menne_3_9_tilt_mass_bound V T (U `\` K rho) D is_V finite_V borel_tail D0 (diameter T).
have tilt_is_measure : is_measure (menne_local_tilt T V).
  change (is_measure (measure_pushforward pi (measure_with_density W (real_total_integrand (menne_tilt_weight T))))).
  apply: measure_pushforward_is_measure.
  apply: (@measure_with_density_is_measure R GB W (varifold_measure is_W)).
  apply: (measure_almost_everywhere_mono (varifold_measure is_W) _ (measure_almost_everywhere_true (varifold_measure is_W))).
  move=> z _; exists (menne_tilt_weight T z)%:E; split; first exact/real_total_integrand_graph.
  by rewrite lee_fin menne_tilt_weightE mdist_ge0.
have cover : U `<=` K rho `|` (U `\` K rho).
  by move=> x Ux; case: (pselect (K rho x))=> hr; [left|right; split].
have eps_nonnegative : (0 <= epsilon%:E)%E by rewrite lee_fin ltW.
have D_nonnegative : (0 <= D%:E)%E by rewrite lee_fin.
have upper_K := le_trans tilt_K (lee_wpmul2l eps_nonnegative
  (le_trans (@measure_mono R X mu measure_mu (K rho) U K_U) mass)).
have upper_tail := le_trans tilt_tail (lee_wpmul2l D_nonnegative tail_K).
exists T; apply: le_trans (@measure_binary_cover R X (menne_local_tilt T V) tilt_is_measure _ _ _ cover) _.
apply: le_trans (leeD upper_K upper_tail) _.
rewrite -!EFinM -EFinD lee_fin.
suff -> : epsilon*M + D*(epsilon*r^+k.+1) = epsilon*(M+D*r^+k.+1) by exact: lexx.
ring.
Qed.

End QuasiMonotonicitySmallTilt.
