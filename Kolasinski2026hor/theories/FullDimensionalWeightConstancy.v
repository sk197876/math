(** MK2, proof of Theorem 10.8, full dimension. On a connected
    open set the stationary weight is a constant multiple of
    Lebesgue measure, by distributional constancy. This is the
    argument in eq:finite:full-dimension applied to the weight. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormMetricScaleContinuity NormRegularity
  InnerNormTopologyAdapters InnerNormConnectedAdapter FiniteCoordinates FiniteNormEquivalence
  InnerConvex NormLinearDomainLaws NormConvexConnected MetricSubsetBackground CoveringFamilyUP
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner MetricClosedBalls
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureSupport MeasurePushforward
  MeasureIntegralUP SummableRealFunctionUP EllipticScalarGradient
  RadonMeasureUP RadonProperPushforward ProperMapUP CompactSupportFunctionUP
  FiniteInnerSmoothSubmanifoldUP EuclideanSubmanifoldUP HausdorffMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardWeakTopology AllardTangentialTestConstancy AllardTangentialMeasureConstancy
  AllardLocalVarifolds AllardLocalFirstVariation AllardLocalVarifoldOpenRestriction
  AllardCompactnessStatement AllardLocalIntegralDensity
  AllardLocalWeightRegularity AllardBesicovitchMeasures.
From MK2 Require Import FullDimensionalWeightTests FullDimensionalSupport SupportRectifiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FullDimensionalWeightConstancy.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation X := (inner_metric_space IP).
Local Notation XN := (real_norm_metric_space hN).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation GB := (grassmann_bundle R n n).

Local Lemma mk2_10_8_full_compact_transport (K : set XN) : @compact XN K -> @compact X K.
Proof.
move=> compact_K.
have continuous_back : continuous (id : XN -> X).
  apply: (@metric_fixed_lipschitz_continuous R XN X _ 1 ler01)=> u v.
  by rewrite inner_metric_distanceE real_norm_metric_distanceE mul1r.
have image : (id : XN -> X) @` K = K.
  by apply/seteqP; split=> x; [move=> [y Ky <-] | move=> Kx; exists x].
rewrite -image.
exact: continuous_compact (continuous_subspaceT continuous_back) compact_K.
Qed.

Local Lemma mk2_10_8_full_radon_norm (mu : set X -> \bar R) :
  is_measure mu -> is_radon_measure mu -> @is_radon_measure R XN mu.
Proof.
move=> measure_mu radon_mu.
have continuous_id : continuous (id : X -> XN).
  apply: (@metric_fixed_lipschitz_continuous R X XN _ 1 ler01)=> u v.
  by rewrite inner_metric_distanceE real_norm_metric_distanceE mul1r.
have proper_id : is_proper_map (id : X -> XN).
  exact: mk2_10_8_full_compact_transport.
have locally_compact_norm : locally_compact (@setT XN) :=
  @finite_norm_locally_compact R E n (@coordinate_basis R n) (@coordinate_basisP R n) N hN.
exact: (@proper_continuous_radon_pushforward R X XN mu measure_mu radon_mu id
  (@metric_hausdorff R XN) locally_compact_norm continuous_id proper_id).
Qed.

Theorem mk2_10_8_full_weight_constant_on_connected_open (V : set GB -> \bar R) (G : set X) (a : X) :
  is_varifold V -> open G -> connected G -> G a -> is_stationary_in V G ->
  exists c : R, 0 <= c /\ forall B, B `<=` G -> varifold_weight V B = (c%:E * L B)%E.
Proof.
move=> is_V open_G connected_G Ga stationary.
have [measure_mu radon_mu] := allard_3_1 is_V.
have radon_norm_mu := mk2_10_8_full_radon_norm measure_mu radon_mu.
have measure_L := euclidean_lebesgue_is_measure R n.
have radon_norm_L := mk2_10_8_full_radon_norm measure_L (euclidean_lebesgue_radon R n).
have open_norm := (inner_norm_openP IP G).1 open_G.
have connected_norm := (inner_norm_connectedP IP G).1 connected_G.
have vanishes (K : set XN) (phi : E -> R^o) :
    compact K -> K `<=` G -> norm_class_all_orders hN hAbs setT phi ->
    (forall x, ~ K x -> phi x = 0) -> forall i : 'I_n,
    is_measure_integral (varifold_weight V)
      (real_total_integrand (fun x => elliptic_scalar_gradient setT phi x (@coordinate_basis R n i))) 0%E.
  move=> compact_K K_G smooth off_K i.
  exact: (@mk2_10_8_full_weight_annihilates_test_derivative R n V G K
    phi (@coordinate_basis R n i) is_V open_G stationary
    (mk2_10_8_full_compact_transport compact_K) compact_K K_G smooth off_K).
have [c constant] := @allard_tangential_test_constancy R n (varifold_weight V) G a
  measure_mu radon_norm_mu open_norm connected_norm Ga vanishes.
have same_tests (phi : XN -> R) : norm_class_all_orders hN hAbs setT phi ->
    @compactly_supported_continuous_functions R XN phi -> @real_function_support R XN phi `<=` G ->
    @radon_value R XN (varifold_weight V) phi = c * @radon_value R XN L phi.
  move=> smooth_phi compact_phi support_phi.
  have identity := constant _ phi (@radon_value R XN L phi) compact_phi.2 support_phi smooth_phi
    (fun x outside => @real_function_zero_off_support R XN phi x outside)
    (@radon_value_integral R XN L measure_L radon_norm_L phi compact_phi).
  exact: (@radon_valueP R XN (varifold_weight V) phi _ identity).
exists c.
exact: (@allard_constant_on_open_of_smooth_tests R n (varifold_weight V) G c a measure_mu
  radon_norm_mu radon_norm_L open_norm Ga same_tests).
Qed.

Theorem mk2_10_8_full_local_weight_constancy (U : set X)
    (V : set (@metric_subset R GB ((@grassmann_bundle_point R n n) @^-1` U)) -> \bar R) :
  open U -> allard_local_varifold V -> (@allard_local_total_first_variation R n n U V U = 0)%E ->
  forall a, U a -> exists (G : set X) (c : R),
    [ /\ open G, G a, G `<=` U, 0 <= c &
      forall A, A `<=` G -> local_varifold_weight V A = (c%:E * L A)%E ].
Proof.
move=> open_U is_V stationary a Ua.
have [K [O [compact_K open_O _ cover]]] := @open_set_compact_exhaustion R n U open_U.
have [j _ Oa] := cover a Ua.
have [open_Oj O_K] := open_O j.
have [compact_Kj K_U] := compact_K j.
have [r r0 small] := (metricType_numDomainType.nbhs_mdistP a (O j)).1
  (open_nbhs_nbhs (conj open_Oj Oa)).
pose G := @metric_open_ball R X a r.
have open_G := @metric_open_ball_open R X a r.
have Ga : G a by change (is_true (mdist a a < r)); rewrite mdistxx.
have G_O : G `<=` O j := small.
have G_K := subset_trans G_O O_K.
have G_U := subset_trans G_K K_U.
have G_Kint : G `<=` interior (K j).
  move=> x Gx; change (nbhs x (K j)).
  exact: (filterS O_K (open_nbhs_nbhs (conj open_Oj (G_O x Gx)))).
have connected_G : connected G.
  apply: (inner_norm_connectedP IP G).2.
  have equivalent : G = [set z : E | N (z-a) < r].
    apply/seteqP; split=> z.
    - change (mdist a z < r -> N (z-a) < r).
      by rewrite (metric_sym a z) inner_metric_distanceE.
    - change (N (z-a) < r -> mdist a z < r).
      by rewrite (metric_sym a z) inner_metric_distanceE.
  rewrite equivalent.
  exact: (@norm_inner_convex_connected R E N hN _ (@norm_open_ball_convex R E N hN a r)).
pose W := @allard_local_base_cut R n n U V (K j).
have is_W : is_varifold W := allard_local_base_cut_varifold is_V compact_Kj K_U.
have measure_variation := allard_local_total_first_variation_is_measure is_V.
have local_zero : (@allard_local_total_first_variation R n n U V G = 0)%E.
  apply/le_anti/andP; split; last exact: measure_nonnegative measure_variation _.
  have upper := @measure_mono R X _ measure_variation G U G_U.
  by rewrite stationary in upper.
have stationarity_W : is_stationary_in W G.
  rewrite /is_stationary_in.
  by rewrite -(@allard_local_total_first_variationE R n n U V is_V (K j) G compact_Kj K_U G_Kint).
have [c [nonnegative constancy]] := mk2_10_8_full_weight_constant_on_connected_open is_W
  open_G connected_G Ga stationarity_W.
exists G, c; split=> // A A_G.
have A_K := subset_trans A_G G_K.
by rewrite -(@local_varifold_weight_base_cut R n n U V (K j) A A_K) constancy.
Qed.

Theorem mk2_10_8_full_dimensional_support (U : set X)
    (V : set (@metric_subset R GB ((@grassmann_bundle_point R n n) @^-1` U)) -> \bar R) :
  open U -> allard_local_varifold V -> (@allard_local_total_first_variation R n n U V U = 0)%E ->
  let S := measure_support (local_varifold_weight V) `&` U in
  [ /\ open S, @is_euclidean_smooth_submanifold R n n S &
    measure_almost_everywhere (local_varifold_weight V) S ].
Proof.
move=> open_U is_V stationary S.
have measure_mu := allard_local_weight_is_measure is_V.
have local := mk2_10_8_full_local_weight_constancy open_U is_V stationary.
have open_S : open S := mk2_10_8_full_support_open measure_mu local.
split; [exact: open_S | exact: mk2_10_8_open_full_smooth open_S |].
have outside_support := @allard_support_complement_null R n (local_varifold_weight V) measure_mu.
have outside_domain : local_varifold_weight V (~` U) = 0%E.
  exact: (@allard_local_weight_null_outside R n n U V _ is_V (fun _ hx => hx)).
rewrite /measure_almost_everywhere /S setCI.
exact (@measure_null_union R X (local_varifold_weight V) measure_mu
  (~` measure_support (local_varifold_weight V)) (~` U) outside_support outside_domain).
Qed.

Corollary mk2_1_1_full_dimensional_support (U : set X)
    (V : set (@metric_subset R GB ((@grassmann_bundle_point R n n) @^-1` U)) -> \bar R) :
  open U -> allard_local_varifold V -> (@allard_local_total_first_variation R n n U V U = 0)%E ->
  let S := measure_support (local_varifold_weight V) `&` U in
  (forall k alpha, (0 < k)%N -> 0 < alpha -> alpha < 1 ->
    @mk2_has_countable_manifold_cover R n n (fun A => @mk2_is_holder_submanifold R n n A k alpha) S) /\
  @mk2_has_countable_manifold_cover R n n (@is_euclidean_smooth_submanifold R n n) S.
Proof.
move=> open_U is_V stationary S.
have local := mk2_10_8_full_local_weight_constancy open_U is_V stationary.
have cover := mk2_10_8_full_dimensional_cover_of_locally_constant_weight
  (allard_local_weight_is_measure is_V) local.
split; last exact: cover.
by move=> k alpha _ alpha0 alpha1; exact: mk2_smooth_cover_is_holder alpha0 (ltW alpha1) cover.
Qed.

Corollary mk2_10_14_full_dimensional_weight_cover (U : set X)
    (V : set (@metric_subset R GB ((@grassmann_bundle_point R n n) @^-1` U)) -> \bar R) :
  open U -> allard_local_varifold V -> (@allard_local_total_first_variation R n n U V U = 0)%E ->
  exists C : set (set X), countable C /\ (forall A, C A -> @is_euclidean_smooth_submanifold R n n A) /\
    measure_almost_everywhere (local_varifold_weight V) (\bigcup_(A in C) A).
Proof.
move=> open_U is_V stationary.
pose S := measure_support (local_varifold_weight V) `&` U.
have [_ smooth carried] := mk2_10_8_full_dimensional_support open_U is_V stationary.
exists [set S]; split; first exact: finite_set_countable (finite_set1 S).
split; first by move=> A ->.
have union_S : (\bigcup_(A in [set S]) A) = S.
  apply/seteqP; split=> x; first by move=> [A ->].
  by move=> Sx; exists S.
by rewrite union_S.
Qed.

End FullDimensionalWeightConstancy.
