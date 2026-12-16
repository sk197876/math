(** Kolasiński, Lemma 10.7. At almost every good point of the
    stationary integral varifold, the positive-integer density
    carrier has the approximate model of order (k, alpha). Its
    approximate tangent is the weight's tangent plane. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import ModuleQuotient GrassmannSubspaces TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates EuclideanRectangularAdjoint HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormRegularityOperations NormFiniteLinearBound NormOpenDomainLaws FiniteInnerSmoothSubmanifoldUP
  MetricClosedBalls MetricSubsetBackground CoveringFamilyUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP MeasureApproximateTangentUP MetricDensities PositiveRadiusLimits
  MetricDensityMonotonicity HausdorffMeasure HausdorffClosedCoverAgreement HausdorffIsometricBijection
  MeasureRestriction BorelRegularMeasureUP.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardVarifolds AllardRectifiableVarifolds AllardGrassmannSubspaces AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalIntegralDensity AllardLocalVarifoldSimilarity AllardCompactnessStatement.
From MK2 Require Import Section8LemmaSetting Section8TiltMeasures ComparisonAdaptedProjections ComparisonSmoothGraph
  DecayLocalGoodPoints DecayTranslation DecayTiltTranslation
  DecayApproximateAtGoodPoint DecayApproximateCarrierTangent SupportDensityCarrier SupportDensityMeasure.
From Santilli2019d Require Import ApproximateSetDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayApproximateDifferentiability.
Variables (R : realType) (d l : nat).
Local Notation m := d.+1.
Local Notation n := (m+l)%N.
Local Notation IP t := (@euclidean_inner_productP R t).
Local Notation E t := (R_n R t).
Local Notation X t := (inner_metric_space (IP t)).
Local Notation GN t := (inner_norm_real_norm (IP t)).
Local Notation XN t := (real_norm_metric_space (GN t)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation Loc U := (@metric_subset R GB (pi @^-1` U)).
Local Notation BN := (@metric_closed_ball R (XN n)).
Local Notation B := (@metric_closed_ball R (X n)).
Local Notation H := (@hausdorff_measure R (X n) m).
Variables (U : set (X n)) (V : set (Loc U) -> \bar R).
Local Notation mu := (local_varifold_weight V).
Local Notation A := (@mk2_support_density_carrier R n m U V).
Local Notation density mu Q := ([set x : X n | partial_function_graph (metric_density m mu) x (Q%:R:R)%:E]).
Local Notation plane T := ([set w : X n | grassmann_val (orthogonal_projector_image (projection_grassmannP T)) w]).

Theorem mk2_10_7_decay_yields_approximate_differentiability (k : nat) (alpha : R) (dim : (m <= n)%N) :
  (2 <= m)%N -> (0 < l)%N -> (0 < k)%N -> 0 < alpha < 1 ->
  open U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n m U V U = 0%E ->
  measure_almost_everywhere mu [set a | A a /\
    exists T : GA, partial_function_graph (@approximate_tangent_plane R n m mu) a T /\
      measure_approximate_tangent_cone (GN n) (measure_restrict H A) m a = plane T /\
      exists P, @santilli_3_8_candidate R n m T dim A a k alpha P].
Proof.
move=> dim_m codim k0 alpha_range open_U integral_V stationary_V.
have is_mu := local_varifold_weight_is_measure integral_V.1.
have m0 := leq_trans (ltn0Sn 1) dim_m.
have ae := @mk2_9_6_local_good_points R n m U V dim open_U integral_V.
have first_ae := @mk2_10_7_carrier_has_first_model R n m U V dim m0 open_U integral_V stationary_V.
have [borel_A _] := mk2_10_7_integral_density_carrier open_U integral_V.
have measured_A := @borel_regular_borel_measurable R (X n) H (@hausdorff_measure_is_measure R (X n) m)
  (@hausdorff_measure_borel_regular R (X n) m) A borel_A.
have [dominates _] := mk2_10_7_integral_density_measure_comparison open_U integral_V.
apply: (measure_almost_everywhere_mono is_mu _ (measure_almost_everywhere_and is_mu ae first_ae)).
move=> a [[in_U [Q [T [Q0 [density_a [T_a [tilt_a errors_a]]]]]]] [Aa first_a]].
have [cone_A first] := first_a T T_a.
have density_upper : (upper_metric_density m mu a < +oo)%E.
  have [eq _] := (@metric_density_graph R (X n) m mu a (Q%:R:R)%:E).1 density_a.
  by rewrite eq ltry.
have carrier_upper : (upper_metric_density m (measure_restrict H A) a < +oo)%E.
  exact: le_lt_trans (@metric_densities_monotone R (X n) m (measure_restrict H A) mu a dominates).2 density_upper.
have [p [q frame]] := @mk2_adapted_projection_pair_exists R m l T.
pose f := (@allard_similarity R n 1 a : X n -> X n).
pose g := (@allard_similarity_inverse R n 1 a : X n -> X n).
pose U0 := g @^-1` U.
have inverse_f := @allard_similarityK R n 1 a ltr01.
have f0 : f a = 0 by rewrite /f /allard_similarity subrr scaler0.
have admissible x : U0 (f x) <-> U x.
  split=> near; first exact (eq_ind _ U near x (inverse_f x)).
  exact (eq_ind_r U near (inverse_f x)).
pose W := @allard_local_similarity R n m 1 a U U0 admissible V.
pose nu := local_varifold_weight W.
have [open_W [integral_W [stationary_W [weight density_W]]]] :=
  @mk2_9_6_translate_stationary_similarity R n m U V a admissible open_U integral_V stationary_V.
have is_nu := local_varifold_weight_is_measure integral_W.1.
have at_zero : density nu Q (0:X n).
  rewrite -f0; exact: (density_W a _).2 density_a.
have fixed_space v : measure_approximate_tangent_cone (GN n) nu m (0:X n) v -> (set_val T : Hom (E n) (E n)) v=v.
  rewrite -f0=> direction.
  have original := (@mk2_9_6_translate_tangent_cone R n m U V a nu a v is_mu is_nu weight).1 direction.
  have cone := (@approximate_tangent_planeE R n m mu a T).1 T_a.
  move: original; rewrite cone=> -[w <-].
  exact (orthogonal_projector_idempotent (projection_grassmannP T) w).
have ball_coord x s : BN x s = B x s.
  by apply/seteqP; split=> y; rewrite /metric_closed_ball /mkset real_norm_metric_distanceE inner_metric_distanceE.
have pre_ball s : f @^-1` B (0%R:X n) s = B a s.
  have transport := @allard_similarity_closed_ball R n 1 a ltr01 a s.
  have origin : @allard_similarity R n 1 a a = 0 := f0.
  by rewrite mul1r origin !ball_coord in transport.
have within_U : nbhs a U := open_nbhs_nbhs (conj open_U in_U).
have [radius radius0 ball] := (metricType_numDomainType.nbhs_mdistP a U).1 within_U.
pose D := radius/2.
have D0 : 0 < D by rewrite /D divr_gt0 ?ltr0n.
have D_small : D < radius by rewrite /D ltr_pdivrMr ?ltr0n // -[ltLHS]mulr1 ltr_pM2l ?ltr1n.
have D_U : B 0 D `<=` U0.
  move=> x near; change (U (g x)); apply: ball.
  have same := @allard_similarity_inverseK R n 1 a ltr01 x.
  have pre : (f @^-1` B 0 D) (g x) := eq_ind_r (B 0 D) near same.
  have orig : B a D (g x) := eq_ind _ (fun S : set (X n) => S (g x)) pre _ (pre_ball D).
  exact: le_lt_trans orig D_small.
have tilt_at_zero : positive_radius_upper_limit (fun s =>
    (mk2_squared_tilt T (allard_local_to_ambient W) (B (0%R:X n) s)/(s^+m)%:E)%E) = 0%E.
  rewrite -tilt_a; congr positive_radius_upper_limit.
  apply: funext=> s.
  by rewrite (@mk2_9_6_translate_squared_tilt R n m a U V T admissible s integral_V.1).
have errors_at_zero e : 0 < e -> exists d', 0 < d' /\ forall s, 0 < s < d' ->
    (nu (B (0%R:X n) s `\` density nu Q) <= (e*s^+m)%:E)%E.
  move=> e0; have [d' [d'0 bound]] := errors_a e e0.
  exists d'; split=> // s near.
  have agree : f @^-1` density nu Q = density mu Q.
    apply/seteqP; split=> x; exact (density_W x _).1 || exact (density_W x _).2.
  pose S := B (0%R:X n) s `\` density nu Q.
  have sets : g @` S = B a s `\` density mu Q.
    rewrite (@allard_similarity_inverse_image R n 1 a ltr01).
    change (f @^-1` S = B a s `\` density mu Q).
    by rewrite /S !setDE preimage_setI -preimage_setC pre_ball agree.
  have masses := eq_trans (weight S) (congr1 mu sets).
  exact (eq_ind_r (fun b : \bar R => (b <= (e*s^+m)%:E)%E) (bound s near) masses).
have shifted_dominates S : (H ((f @` A) `&` S) <= nu S)%E.
  have inverse_g := @allard_similarity_inverseK R n 1 a ltr01.
  have iso x y : mdist (g x) (g y) = mdist x y.
    by rewrite !inner_metric_distanceE /g /allard_similarity_inverse invr1 !scale1r opprD addrACA subrr add0r.
  have sets : g @` ((f @` A) `&` S) = A `&` (g @` S).
    apply/seteqP; split=> x.
    - move=> [y [[z Az <-] Sy] <-]; split.
      + have cancelled : g (f z)=z := inverse_f z.
        exact (eq_ind_r A Az cancelled).
      by exists (f z).
    move=> [Ax [y Sy same]]; exists y; last exact same.
    split; last exact Sy.
    exists (g y); first exact (eq_ind_r A Ax same).
    exact (inverse_g y).
  have weight_eq : nu S = mu (g @` S) := weight S.
  have mass := @hausdorff_bijective_isometry_invariance R (X n) (X n) g f inverse_g inverse_f iso m
    ((f @` A) `&` S).
  have equal := eq_trans (congr1 H (esym sets)) mass.
  have cap := dominates (g @` S).
  have estimate := eq_ind _ (fun h => (h <= mu (g @` S))%E) cap _ equal.
  exact (eq_ind_r (fun w => (H ((f @` A) `&` S) <= w)%E) estimate weight_eq).
have centred : (f : X n -> X n) = (fun z : X n => z-a).
  by apply: funext=> z; rewrite /f /allard_similarity scale1r.
rewrite centred in shifted_dominates.
split; first exact Aa.
exists T; split; first exact T_a.
split; first exact cone_A.
exact: (@mk2_10_7_at_good_point R d l Q k U0 W T p q A a D dim dim_m codim Q0 k0
  D0 D_U open_W integral_W stationary_W frame at_zero fixed_space tilt_at_zero errors_at_zero
  measured_A shifted_dominates carrier_upper first alpha alpha_range).
Qed.

End DecayApproximateDifferentiability.
