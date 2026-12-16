(** Kolasiński, Theorem 9.25. At the good points of 9.6, translate
    to the centre, use the canonical comparison family, and translate
    the graphs and their height decay back to the original coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates EuclideanRectangularAdjoint HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormRegularityOperations NormFiniteLinearBound NormOpenDomainLaws FiniteInnerSmoothSubmanifoldUP
  MetricClosedBalls MetricSubsetBackground CoveringFamilyUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP MeasureApproximateTangentUP MetricDensities PositiveRadiusLimits.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardVarifolds AllardRectifiableVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalIntegralDensity AllardLocalVarifoldSimilarity AllardCompactnessStatement.
From MK2 Require Import Section8LemmaSetting Section8TiltMeasures ComparisonAdaptedProjections ComparisonSmoothGraph
  DecayComparisonFrame DecayExcess DecaySupremum DecayLocalGoodPoints DecayTranslation DecayTiltTranslation
  DecayBetaTranslation DecayAtCenteredGoodPoint.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Decay.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation XN := (real_norm_metric_space (GN n)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation Loc U := (@metric_subset R GB (pi @^-1` U)).
Local Notation B := (@metric_closed_ball R (X n)).
Local Notation BN := (@metric_closed_ball R XN).
Local Notation J p := (euclidean_rectangular_adjoint p).
Local Notation I q := (euclidean_rectangular_adjoint q).
Local Notation M a p q f := ((fun x : X m => (a+(J p x+I q (f x)) : X n)) @` setT).
Local Notation M0 p q f := ((fun x : X m => (J p x+I q (f x) : X n)) @` setT).

Lemma mk2_9_25_smooth_translated_graph (a : X n) (T : GA) (p : Hom (E n) (E m))
    (q : Hom (E n) (E l)) (g : X m -> X l) :
  mk2_8_2_projections T p q -> norm_class_all_orders (GN m) (GN l) setT g ->
  @is_euclidean_smooth_submanifold R n m (M a p q g).
Proof.
move=> frame smooth.
have [_ [_ [_ [sum _]]]] := mk2_9_2_comparison_frame frame.
pose p0 := p a; pose q0 := q a.
pose translate x := (x-p0 : E m).
pose g' x := (q0+g (translate x) : E l).
have smooth_order d : norm_class (GN m) (GN l) setT g' d.
  pose idm := hom_of_linear (linear_id (E m)).
  have bounded := @norm_finite_linear_bounded R (E m) (E m) (N m) (N m) (GN m) (GN m)
    m _ (@coordinate_basisP R m) idm.
  have identity : norm_class (GN m) (GN m) setT (fun x : E m => x) d.
    have control := @norm_class_linear R (E m) (E m) (N m) (N m) (GN m) (GN m) setT idm d
      (fun x _ => norm_full_domain_interior (N m) x) bounded.
    apply: (norm_class_domain_agreement _ control)=> x _.
    by rewrite /idm hom_of_linearE.
  have constant_p := @norm_class_constant R (E m) (E m) (N m) (N m) (GN m) (GN m) setT p0 d
    (fun x _ => norm_full_domain_interior (N m) x).
  have basis := @norm_class_subtract R (E m) (E m) (N m) (N m) (GN m) (GN m) setT _ _ d identity constant_p.
  have composed := @norm_class_compose_on R (E m) (E m) (E l) (N m) (N m) (N l) (GN m) (GN m) (GN l)
    setT setT translate g d (fun _ _ => Logic.I) basis (smooth d).
  exact: (@norm_class_add R (E m) (E l) (N m) (N l) (GN m) (GN l) setT _ _ d
    (@norm_class_constant R (E m) (E l) (N m) (N l) (GN m) (GN l) setT q0 d
      (fun x _ => norm_full_domain_interior (N m) x)) composed).
have image x : J p (x+p0)+I q (g' (x+p0)) = a+(J p x+I q (g x)).
  rewrite /g' /translate addrK [x+p0]addrC.
  rewrite -[J p (p0+x)]hom_as_linearE -[I q (q0+g x)]hom_as_linearE !linearD !hom_as_linearE addrACA.
  by rewrite -[J p p0+I q q0](sum a).
have equal : M a p q g = (fun x : X m => (J p x+I q (g' x) : X n)) @` setT.
  apply/seteqP; split=> z [x _ <-].
  - by exists (x+p0); last rewrite image.
  exists (x-p0); first exact Logic.I.
  by rewrite -image subrK.
rewrite equal.
exact: (@mk2_10_13_smooth_graph_is_submanifold R m l T p q g' frame smooth_order).
Qed.

Variables (U : set (X n)) (V : set (Loc U) -> \bar R).
Local Notation mu := (local_varifold_weight V).
Local Notation beta W V T a s A := (@mk2_9_8_beta R m l W T a s V A).
Local Notation zeta beta := (@mk2_9_25_decay_supremum R beta).
Local Notation density mu Q := ([set x : X n | partial_function_graph (metric_density m mu) x (Q%:R:R)%:E]).

Theorem mk2_9_25_decay (contraction : R) :
  (2 <= m)%N -> (0 < l)%N -> open U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n m U V U = 0%E -> 0 < contraction < 1 ->
  measure_almost_everywhere mu [set a | U a /\
    exists (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)) (r : R) (u : R -> X m -> X l),
      partial_function_graph (@approximate_tangent_plane R n m mu) a T /\ mk2_8_2_projections T p q /\
      let b s := fine (beta U V T a s (M a p q (u s))) in
      0 < r <= 1 /\
      (forall s, 0 < s < r -> @is_euclidean_smooth_submanifold R n m (M a p q (u s)) /\
        beta U V T a s (M a p q (u s)) \is a fin_num) /\
      (forall s, 0 < s < r -> b s <= zeta b s) /\
      (exists B0, forall s, 0 < s < r -> zeta b s <= B0) /\
      forall s, 0 < (2:R)^+20*s < r -> zeta b s <= contraction*zeta b ((2:R)^+20*s)].
Proof.
move=> dim codim open_U integral_V stationary_V contraction_range.
have is_mu := local_varifold_weight_is_measure integral_V.1.
have ae := @mk2_9_6_local_good_points R n m U V (leq_addr l m) open_U integral_V.
apply: (@measure_almost_everywhere_mono R (X n) mu is_mu _ _ _ ae)=> a [in_U [Q [T [Q0 [density_a [T_a [tilt_a errors_a]]]]]]].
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
have [d d0 ball] := (metricType_numDomainType.nbhs_mdistP a U).1 within_U.
pose D := d/2.
have D0 : 0 < D by rewrite /D divr_gt0 ?ltr0n.
have D_small : D < d by rewrite /D ltr_pdivrMr ?ltr0n // -[ltLHS]mulr1 ltr_pM2l ?ltr1n.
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
have [r [u [r_range [smooth [bounded [contracts rest]]]]]] :=
  @mk2_9_25_decay_at_centered_good_point R k l Q U0 W T p q contraction D 1
    ltr01 dim codim Q0 contraction_range D0 D_U open_W integral_W stationary_W frame at_zero fixed_space tilt_at_zero errors_at_zero.
have beta_same s : beta U V T a s (M a p q (u s)) = beta U0 W T (0%R:X n) s (M0 p q (u s)).
  have shift : (fun y : X n => a+y) = g by apply: funext=> y; rewrite /g /allard_similarity_inverse invr1 scale1r.
  have original : (fun y : X n => a+y) @` M0 p q (u s) = M a p q (u s).
    apply/seteqP; split=> x.
    - by move=> [_ [y _ <-] <-]; exists y.
    by move=> [y _ <-]; exists (J p y+I q (u s y)); [exists y|].
  have actual := @mk2_9_25_beta_translation_for_similarity R m l a U V g W T s (M0 p q (u s))
    (esym shift) integral_V.1 integral_W.1 weight.
  have graph_eq : g @` M0 p q (u s) = M a p q (u s).
    exact (eq_trans (congr1 (fun h => h @` M0 p q (u s)) (esym shift)) original).
  by rewrite graph_eq in actual.
have function_eq : (fun s => fine (beta U V T a s (M a p q (u s)))) =
    (fun s => fine (beta U0 W T (0%R:X n) s (M0 p q (u s)))).
  by apply: funext=> s; rewrite beta_same.
split; first exact in_U.
exists T,p,q,r,u.
split; first exact T_a.
split; first exact frame.
split; first exact r_range.
split.
- move=> s near; have [smooth_f [_ finite]] := smooth s near.
  split; first exact: mk2_9_25_smooth_translated_graph frame smooth_f.
  exact (eq_ind_r (fun b : \bar R => b \is a fin_num) finite (beta_same s)).
move: rest=> [? [? [? [? [? [? [? [? [? [? [? [? [? [? [? [? data]]]]]]]]]]]]]]]].
move: data=> [? [? [? [? [? [? [? [? [? [? [? [? [? upper]]]]]]]]]]]]].
rewrite function_eq.
split; last exact (conj bounded contracts).
by move=> s near; rewrite beta_same; exact: (upper s near).2.
Qed.

End Decay.
