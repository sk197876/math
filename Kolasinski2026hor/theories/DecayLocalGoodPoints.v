(** Kolasiński, Lemma 9.6(6). Exhaust the open domain by relatively
    compact open sets and transfer the good-point properties of
    the finite cuts back to the original local varifold. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness NormMetric MetricSubsetBackground MetricClosedBalls CoveringFamilyUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureIndexedCover MeasureRestriction MeasurePushforward
  MeasureApproximateTangentUP MeasureApproximateTangentCriterion MetricDensities PositiveRadiusEventualCongruence
  PositiveRadiusLimits PartialFunctionUP RadonMeasureUP SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardRectifiableSeries
  AllardLocalVarifolds AllardLocalIntegralDensity AllardLocalWeightRegularity AllardLocalVarifoldOpenRestriction
  AllardLocalFiniteAmbientIntegral AllardDensityExistence AllardCompactnessStatement.
From MK2 Require Import Section8TiltMeasures DecayGoodPointsOnFiniteCut.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayLocalGoodPoints.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation G := (projection_grassmann R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation B := (@metric_closed_ball R X).
Local Notation BN := (@metric_closed_ball R XN).
Variables (U : set X) (V : set (Loc U) -> \bar R).
Local Notation mu := (local_varifold_weight V).
Local Notation stratum mu Q := ([set x : X | partial_function_graph (metric_density m mu) x (Q%:R:R)%:E]).

Definition mk2_9_6_good_point (a : X) := U a /\ exists (Q : nat) (T : G),
  (0 < Q)%N /\ stratum mu Q a /\ partial_function_graph (@approximate_tangent_plane R n m mu) a T /\
  positive_radius_upper_limit (fun s => (mk2_squared_tilt T (allard_local_to_ambient V) (B a s)/(s^+m)%:E)%E) = 0%E /\
  forall e : R, 0 < e -> exists d, 0 < d /\ forall s, 0 < s < d -> (mu (B a s `\` stratum mu Q) <= (e*s^+m)%:E)%E.

Theorem mk2_9_6_local_good_points :
  (m <= n)%N -> open U -> is_local_integral_varifold V -> measure_almost_everywhere mu mk2_9_6_good_point.
Proof.
move=> dim open_U integral_V.
have is_V := integral_V.1.
have is_mu := local_varifold_weight_is_measure is_V.
have [K [O [compact_K open_O _ covers]]] := @open_set_compact_exhaustion R n U open_U.
have local j : mu (O j `\` mk2_9_6_good_point) = 0%E.
  have [open_cut O_K] := open_O j.
  have [compact_cut K_U] := compact_K j.
  have O_U := subset_trans O_K K_U.
  pose W := @allard_local_open_restrict R n m U (O j) V.
  pose Wa := allard_local_to_ambient W.
  pose nu := local_varifold_weight W.
  have I_W := @allard_local_open_restrict_integral R n m U (O j) O_U open_cut V integral_V.
  have is_nu := local_varifold_weight_is_measure I_W.1.
  have same S : S `<=` O j -> nu S = mu S := @allard_local_open_restrict_weight_agree R n m U (O j) V S.
  have eq_density a b : O j a -> partial_function_graph (metric_density m nu) a b <->
      partial_function_graph (metric_density m mu) a b :=
    @allard_local_open_restrict_density R n m U (O j) open_cut V a b.
  have mass_K : (mu (K j) < +oo)%E.
    pose Vk := @allard_local_base_cut R n m U V (K j).
    have r_Vk := (allard_3_1 (@allard_local_base_cut_varifold R n m U V (K j) is_V compact_cut K_U)).2.
    have actual : varifold_weight Vk (K j) = mu (K j) by rewrite allard_local_base_cut_weight setIid.
    rewrite -actual; exact (@radon_compact_finite R X (varifold_weight Vk) r_Vk (K j) compact_cut).
  have finite_nu : (nu setT < +oo)%E.
    rewrite /nu /W allard_local_open_restrict_weight setTI.
    exact: le_lt_trans (measure_mono is_mu O_K) mass_K.
  have finite_W : (W setT < +oo)%E.
    have <- : nu setT = W setT by rewrite /nu /local_varifold_weight /varifold_weight
      /allard_local_to_ambient /measure_pushforward !preimage_setT.
    exact finite_nu.
  have I_Wa := @allard_finite_local_to_ambient_integral R n m (O j) W open_cut I_W finite_W.
  have density_ae := @allard_local_3_5_1_c R n m (O j) W open_cut I_W.
  have good_cut := @mk2_9_6_good_points_on_finite_cut R n m Wa dim (integral_varifold_rectifiable I_Wa) finite_nu density_ae.
  have on_cut : O j `\` mk2_9_6_good_point `<=` O j by move=> x [inside _].
  rewrite -(same _ on_cut).
  apply: (@measure_null_subset R X nu is_nu _ _ _ good_cut)=> a [on_O failure] good_a.
  apply: failure; split; first exact: O_U a on_O.
  have [Q [T [Q0 [density_a [T_a [tilt_a errors_a]]]]]] := good_a.
  have near_O : nbhs a (O j) := open_nbhs_nbhs (conj open_cut on_O).
  have [d d0 ball] := (metricType_numDomainType.nbhs_mdistP a (O j)).1 near_O.
  have contained r : r < d -> B a r `<=` O j by move=> rd x ax; exact: ball x (le_lt_trans ax rd).
  have norm_ball r : BN a r = B a r.
    by apply/seteqP; split=> x; rewrite /metric_closed_ball /mkset real_norm_metric_distanceE inner_metric_distanceE.
  have cone_equal : measure_approximate_tangent_cone (inner_norm_real_norm IP) nu m a =
      measure_approximate_tangent_cone (inner_norm_real_norm IP) mu m a.
    have upper_same v e :
        let S := @approximate_direction_cone R (R_n R n) (inner_norm IP) a v e in
        upper_metric_density m (measure_restrict nu S) (a:XN) = upper_metric_density m (measure_restrict mu S) (a:XN).
      move=> S.
      apply: ((@metric_densities_local_congr R XN m (measure_restrict nu S) (measure_restrict mu S) a d d0 _).1).
      move=> r /andP[_ rd]; rewrite /measure_restrict norm_ball; apply: same=> x [_ ax].
      exact: contained r rd x ax.
    apply/seteqP; split=> v.
    - move=> hv.
      have dir := (@measure_approximate_tangent_directional_criterion R (R_n R n) (inner_norm IP) (inner_norm_real_norm IP) nu m a v is_nu).1 hv.
      apply: ((@measure_approximate_tangent_directional_criterion R (R_n R n) (inner_norm IP) (inner_norm_real_norm IP) mu m a v is_mu).2).
      move=> e e0; exact (eq_ind _ (fun b : \bar R => (0 < b)%E) (dir e e0) _ (upper_same v e)).
    move=> hv.
    have dir := (@measure_approximate_tangent_directional_criterion R (R_n R n) (inner_norm IP) (inner_norm_real_norm IP) mu m a v is_mu).1 hv.
    apply: ((@measure_approximate_tangent_directional_criterion R (R_n R n) (inner_norm IP) (inner_norm_real_norm IP) nu m a v is_nu).2).
    move=> e e0; exact (eq_ind_r (fun b : \bar R => (0 < b)%E) (dir e e0) (upper_same v e)).
  have actual_T : partial_function_graph (@approximate_tangent_plane R n m mu) a T.
    apply/approximate_tangent_planeE; rewrite -cone_equal.
    exact: ((@approximate_tangent_planeE R n m nu a T).1 T_a).
  have tilt_eq r : 0 < r < d -> mk2_squared_tilt T Wa (B a r) = mk2_squared_tilt T (allard_local_to_ambient V) (B a r).
    move=> /andP[_ rd]; rewrite /mk2_squared_tilt /measure_pushforward.
    exact: (@allard_local_open_restrict_with_density R n m U (O j) open_cut V _ _ is_V
      (fun z hz => contained r rd z.1 hz)).
  have [upper_eq _] := @positive_radius_limits_eventual_congr R
    (fun s => (mk2_squared_tilt T Wa (B a s)/(s^+m)%:E)%E)
    (fun s => (mk2_squared_tilt T (allard_local_to_ambient V) (B a s)/(s^+m)%:E)%E)
    d d0 (fun s sr => congr1 (fun t : \bar R => (t/(s^+m)%:E)%E) (tilt_eq s sr)).
  exists Q,T; split=> //; split; first exact: (eq_density a _ on_O).1 density_a.
  split=> //; split; first by rewrite -upper_eq.
  move=> e e0; have [d' [d'0 bound]] := errors_a e e0.
  exists (Num.min d d'); split; first by rewrite lt_min d0 d'0.
  move=> s /andP[s0 small_s]; move: small_s; rewrite lt_min=> /andP[sd sd'].
  have eq : B a s `\` stratum nu Q = B a s `\` stratum mu Q.
    apply/seteqP; split=> x [inside outside]; split=> // hx.
    + exact: outside ((eq_density x _ (contained s sd x inside)).2 hx).
    exact: outside ((eq_density x _ (contained s sd x inside)).1 hx).
  have estimate := bound s (andb_true_intro (conj s0 sd')).
  have within : B a s `\` stratum mu Q `<=` O j.
    by move=> x [inside _]; exact: contained s sd x inside.
  have mass := eq_trans (congr1 nu eq) (same _ within).
  exact (eq_ind _ (fun mass : \bar R => (mass <= (e*s^+m)%:E)%E) estimate _ mass).
have cover : ~` mk2_9_6_good_point `<=` (~` U) `|` \bigcup_j (O j `\` mk2_9_6_good_point).
  move=> x bad; case: (pselect (U x))=> [on_U | outside]; last by left.
  have [j _ on_O] := covers x on_U.
  by right; exists j.
apply: (measure_null_subset is_mu cover).
apply: (@measure_null_union R X mu is_mu _ _); first exact: allard_local_weight_outside is_V.
exact: (@measure_null_countable_union R X nat mu is_mu setT _ (countableP _) (fun j _ => local j)).
Qed.

End DecayLocalGoodPoints.
