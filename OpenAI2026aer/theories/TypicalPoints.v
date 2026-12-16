(** OpenAI (2026), proof of Theorem 1.1 and the beginning of section 7.
    At almost every point the weight has positive integer density,
    the complement of the corresponding density stratum has zero density
    and the dilations converge weakly on the Grassmann bundle. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology sequences normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm NormMetric RealMetricBackground InnerMetric HilbertFormCompactness Hom MetricSubsetBackground
  MetricClosedBalls MetricDensities MetricDensityZeroPowerMass EuclideanDistributionMeasureContext
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureApproximateTangentUP PartialFunctionUP MeasureSupport
  HomeomorphismUP EquivariantPushforward DaniellSpacePushforward CompactSupportFunctionUP CompactSupportUniformBound
  PositiveRadiusLimits PositiveRadiusLimitCongruence PositiveRadiusEventualCongruence.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement
  AllardLocalWeightRegularity AllardLocalVarifoldRestriction AllardLocalVarifoldOpenRestriction
  AllardLocalIntegralDensity AllardLocalLimitStationary AllardLocalVarifoldSimilarity
  AllardFirstVariationFunctional AllardVarifoldBlowup AllardWeakTopology
  AllardWeakConvergence AllardRectifiabilityCriterion AllardImageVarifoldMaps.
From MK2 Require Import DecayLocalGoodPoints Section8TiltMeasures.
From OpenAI2026aer Require Import PlaneTangent.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Import numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TypicalPoints.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation GA := (projection_grassmann R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation KB := (@compactly_supported_continuous_functions R GB).
Local Notation B := (@metric_closed_ball R X).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation cut C := (@allard_local_base_cut R n k U V C).

(** Source for [aer_density_stratum]: blueprint thm:main, the sets E_q.
    Multiplicity agrees almost everywhere with the metric density. *)
Definition aer_density_stratum (q : nat) : set X :=
  [set x | partial_function_graph (metric_density k mu) x (q%:R : R)%:E].

(** Source for [aer_plane_limit]: blueprint ce:new-typical,
    eq:ce:typical. The dilation factor t is the reciprocal radius. *)
Definition aer_plane_limit (a : X) (T : GA) (q : nat) : Prop :=
  forall phi : GB -> R, KB phi ->
    (fun t : R => t^+k * radon_value V
      (fun z : L => phi (t *: ((inc z).1-a), (inc z).2))) @ +oo -->
    radon_value (aer_plane_varifold T q%:R) phi.

(** Source for [aer_typical_point]: blueprint ce:new-typical,
    eq:ce:typical, together with the approximate plane and tilt estimate
    used in the proof of thm:main. *)
Definition aer_typical_point (a : X) : Prop :=
  U a /\ exists (q : nat) (T : GA),
    (0 < q)%N /\ aer_density_stratum q a /\
    partial_function_graph (@approximate_tangent_plane R n k mu) a T /\
    aer_plane_limit a T q /\
    positive_radius_upper_limit (fun s => (mk2_squared_tilt T
      (allard_local_to_ambient V) (B a s) / (s^+k)%:E)%E) = 0%E /\
    forall e : R, 0 < e -> exists d, 0 < d /\ forall s, 0 < s <= d ->
      (mu (B a s `\` aer_density_stratum q) <= (e*s^+k)%:E)%E.

(** Source for [aer_cut_tangent_plane]: blueprint thm:main.
    The measures of all subsets of the neighbourhood agree for the
    local weight and the weight of the compact restriction. *)
Lemma aer_cut_tangent_plane (a : X) (T : GA) (C : set X) :
  interior C a -> partial_function_graph (@approximate_tangent_plane R n k mu) a T ->
  partial_function_graph (@approximate_tangent_plane R n k (varifold_weight (cut C))) a T.
Proof.
move=> inside /approximate_tangent_planeE tangent.
apply/approximate_tangent_planeE; rewrite -tangent.
have open_C : @open XN (interior C).
  exact: (@open_comp XN X id (interior C)
    (fun x _ => @euclidean_distribution_norm_to_inner R n x) (open_interior C)).
have same S := @allard_density_local_agreement R XN k
  (measure_restrict (varifold_weight (cut C)) (~` S)) (measure_restrict mu (~` S))
  (interior C) a open_C inside
  (fun A sub => @local_varifold_weight_base_cut R n k U V C ((~` S) `&` A)
    (subset_trans (@subIsetr X (~` S) A) (subset_trans sub (@interior_subset X C)))) 0%E.
apply/seteqP; split=> v hv S hS; apply: hv.
- exact: (same S).2 hS.
exact: (same S).1 hS.
Qed.

(** Source for [aer_cut_variation_density]: blueprint thm:main.
    The boundary of the compact restriction does not meet the point. *)
Lemma aer_cut_variation_density (a : X) (C : set X) :
  allard_local_varifold V -> variation U = 0%E ->
  compact C -> C `<=` U -> interior C a ->
  upper_metric_density k.-1 (total_first_variation (cut C)) a = 0%E.
Proof.
move=> is_V stationary compact_C C_U inside.
have [r r0 small] := (metricType_numDomainType.nbhs_mdistP a (interior C)).1
  (open_nbhs_nbhs (conj (open_interior C) inside)).
have zero s : 0 < s < r ->
    metric_ball_density k.-1 (total_first_variation (cut C)) a s = 0%E.
  move=> /andP[_ sr].
  have sub : B a s `<=` interior C by move=> x hx; exact: small x (le_lt_trans hx sr).
  have contained := subset_trans sub (subset_trans (@interior_subset X C) C_U).
  have null := measure_null_subset (allard_local_total_first_variation_is_measure is_V)
    contained stationary.
  by rewrite /metric_ball_density -(allard_local_total_first_variationE is_V compact_C C_U sub)
    null mul0e.
have [upper _] := @positive_radius_limits_eventual_congr R
  (metric_ball_density k.-1 (total_first_variation (cut C)) a)
  (fun _ => 0%E) r r0 zero.
by rewrite /upper_metric_density upper (positive_radius_limits_constant 0%E).1.
Qed.

(** Source for [aer_local_plane_limit]: blueprint ce:new-typical.
    A fixed compactly supported test, pulled back by large dilations,
    vanishes off the compact neighbourhood. *)
Lemma aer_local_plane_limit (a : X) (T : GA) (q : nat) :
  (0 < k)%N -> open U -> allard_local_varifold V -> variation U = 0%E ->
  U a -> aer_density_stratum q a ->
  partial_function_graph (@approximate_tangent_plane R n k mu) a T ->
  aer_plane_limit a T q.
Proof.
move=> k0 open_U is_V stationary Ua density tangent phi compact_phi.
have [K [O [compact_K open_O _ covers]]] := @open_set_compact_exhaustion R n U open_U.
have [j _ Oj] := covers a Ua.
have [compact_C C_U] := compact_K j.
have [open_G G_C] := open_O j.
have inside : interior (K j) a.
  exact: (filterS G_C (open_nbhs_nbhs (conj open_G Oj))).
have is_cut := allard_local_base_cut_varifold is_V compact_C C_U.
have density_cut := (@allard_density_local_agreement R X k
  (varifold_weight (cut (K j))) mu (O j) a open_G Oj
  (fun A sub => @local_varifold_weight_base_cut R n k U V (K j) A (subset_trans sub G_C))
  (q%:R : R)%:E).2 density.
have plane_cut := aer_cut_tangent_plane inside tangent.
have zero := aer_cut_variation_density is_V stationary compact_C C_U inside.
have weak := aer_plane_blowup_limit k0 is_cut density_cut plane_cut zero.
have convergence :
    (fun t : R => radon_value (varifold_blowup (cut (K j)) a t) phi) @ +oo -->
    radon_value (aer_plane_varifold T q%:R) phi.
  exact: (@allard_weak_cvg R GB
  ((fun t : R => varifold_blowup (cut (K j)) a t) @ +oo)
  (aer_plane_varifold T q%:R) _).1 weak phi compact_phi.
have [r r0 small] := (metricType_numDomainType.nbhs_mdistP a (O j)).1
  (open_nbhs_nbhs (conj open_G Oj)).
have compact_bases : compact (pi @` real_function_support phi).
  exact: (continuous_compact (continuous_subspaceT (@grassmann_bundle_point_continuous R n k)) compact_phi.2).
have [m bound] := allard_compact_origin_ball compact_bases.
move=> A near_A.
have large := nbhs_pinfty_gt (num_real (m%:R/r : R)).
apply: (filterS _ (filterI large (convergence A near_A)))=> t [far at_t].
have t0 : 0 < t := le_lt_trans (divr_ge0 (ler0n _ _) (ltW r0)) far.
pose pull (z : GB) := phi (t *: (z.1-a), z.2).
have homeo := @allard_bundle_similarity_homeomorphism R n k t a t0.
have compact_pull : KB pull.
  exact: (@compactly_supported_compose R GB GB _ (homeomorphism_continuous homeo)
    (homeomorphism_with_inverse_proper homeo) phi compact_phi).
have off_C z : ~ (K j) z.1 -> pull z = 0.
  move=> outside; apply: (@real_function_zero_off_support R GB phi _)=> at_z.
  apply: outside; apply: G_C; apply: small.
  have scaled := bound _ (imageP pi at_z).
  change (is_true (mdist (0:X) (t *: (z.1-a) : X) <= m%:R)) in scaled.
  rewrite inner_metric_distanceE sub0r inner_normN inner_normZ (gtr0_norm t0) in scaled.
  change (is_true (mdist a (z.1:X) < r)).
  rewrite inner_metric_distanceE -[a-z.1]opprB inner_normN -(ltr_pM2l t0).
  by apply: le_lt_trans scaled _; move: far; rewrite ltr_pdivrMr.
change (A (radon_value (varifold_blowup (cut (K j)) a t) phi)) in at_t.
rewrite (varifold_blowup_radon_value a is_cut t0 compact_phi)
  (@allard_local_cut_radon_value R n k U V (K j) pull is_V compact_C C_U compact_pull off_C) in at_t.
exact: at_t.
Qed.

(** Source for [aer_typical_points_ae]: OpenAI (2026), Theorem 1.1,
    eq:in:typical-defect and eq:ce:typical of the blueprint.
    Apply the differentiation results of Kolasiński, Lemma 9.6(6). *)
Theorem aer_typical_points_ae :
  (0 < k <= n)%N -> open U -> is_local_integral_varifold V -> variation U = 0%E ->
  measure_almost_everywhere mu aer_typical_point.
Proof.
move=> /andP[k0 kn] open_U integral_V stationary.
have good := @mk2_9_6_local_good_points R n k U V kn open_U integral_V.
apply: (measure_almost_everywhere_mono (local_varifold_weight_is_measure integral_V.1) _ good).
move=> a [Ua [q [T [q0 [density [tangent [tilt small]]]]]]].
have limit := aer_local_plane_limit k0 open_U integral_V.1 stationary Ua density tangent.
split=> //; exists q, T; split=> //; split=> //; split=> //; split=> //; split=> //.
move=> e e0; have [d [d0 less]] := small e e0.
have half0 : 0 < d/2 by rewrite divr_gt0.
have half_lt : d/2 < d by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
exists (d/2); split=> // s /andP[s0 sd].
by apply: less; rewrite s0 (le_lt_trans sd half_lt).
Qed.
End TypicalPoints.
