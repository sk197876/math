(** Menne (2010), proof of 3.1, p. 379.
    Join the local volume formulas on a slice of the open
    ball, retaining its one constant positive multiplicity
    and the ambient Hausdorff measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormMetricScaleContinuity EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner EuclideanClosedBallCompact MetricClosedBalls
  HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction MeasureRestrictionSupport MeasurePushforward
  MeasureScaleIntegral MeasureScaleBorelRegular RadonMeasureUP RadonBorelRegularity RadonCompactRestriction
  CompactFiniteMeasurePushforward StructureEuclideanFiniteRadon.
From Menne2010 Require Import FlatLayerSliceGluing FlatLayerSliceHausdorff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerWholeSliceMass.
Variables (R : realType) (k l : nat).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation Y := (inner_metric_space (P k)).
Local Notation F n := (real_norm_metric_space (inner_norm_real_norm (P n))).
Local Notation L := (@euclidean_lebesgue_measure R k).
Variables (mu : set X -> \bar R) (p : X -> F k) (q : X -> F l) (j : F k -> F l -> X).
Hypothesis split_p : forall u v, p (j u v) = u.
Hypothesis split_q : forall u v, q (j u v) = v.
Hypothesis join_cancel : forall z, j (p z) (q z) = z.
Hypothesis square_distance : forall x y : X, (mdist x y)^+2 =
  (mdist (p x) (p y))^+2 + (mdist (q x) (q y))^+2.
Variables (a : X) (r : R) (y : F l) (m : nat).
Local Notation U := [set x : X | mdist a x < r].
Local Notation S := (U `&` (q @^-1` [set y])).
Local Notation section := (fun z : Y => j z y).
Local Notation H := (section @^-1` U).
Local Notation mass C := (mu ((p @^-1` C) `&` (q @^-1` [set y]))).

Theorem menne_flat_layer_whole_slice_mass :
  is_measure mu -> is_radon_measure mu -> continuous p -> continuous q ->
  0 < r -> (0 < m)%N ->
  (forall z : Y, H z -> exists W : set Y, [ /\ open W, W z, W `<=` H &
    forall C : set Y, C `<=` W -> mass C = (L C*(m%:R)%:E)%E ]) ->
  forall A : set X, A `<=` S -> mu A = ((m%:R)%:E * @hausdorff_measure R X k A)%E.
Proof.
move=> measure_mu radon_mu cp cq r0 m0 local.
have positive_m : (0 < (m%:R : R))%R by rewrite ltr0n.
have continuous_section : continuous section.
  apply: (@metric_fixed_lipschitz_continuous R Y X section 1 ler01)=> u v.
  rewrite mul1r -(ler_sqr (mdist_ge0 (section u) (section v)) (mdist_ge0 u v)) square_distance
    !split_p !split_q mdistxx expr0n // addr0.
  exact: lexx.
have open_H : open H :=
  (continuousP section).1 continuous_section U (@metric_open_ball_open R X a r).
pose J := (@metric_closed_ball R X a r) `&` (q @^-1` [set y]).
have compact_J : compact J.
  apply: (@subclosed_compact X J (@metric_closed_ball R X a r)).
  - apply: closedI (@metric_closed_ball_closed R X a r) _.
    exact: (continuous_closedP q).1 cq _ (compact_closed (@metric_hausdorff R (F l)) (@compact_set1 (F l) y)).
  - exact: euclidean_closed_metric_ball_compact.
  - by move=> z [hz _].
pose p_inner (x : X) := (p x : Y).
have cp_inner : continuous p_inner.
  move=> x; exact: continuous_comp (@cp x) (@euclidean_distribution_norm_to_inner R k (p x)).
pose rho := measure_pushforward p_inner (measure_restrict mu J).
have [measure_rho [regular_rho finite_rho]] :=
  @compact_finite_continuous_pushforward R X Y mu measure_mu (radon_borel_regular measure_mu radon_mu)
    J p_inner (@metric_hausdorff R Y) compact_J (@radon_compact_finite R X mu radon_mu J compact_J) cp_inner.
have radon_rho := @structure_euclidean_finite_borel_radon R k rho measure_rho regular_rho finite_rho.
pose CA := @metric_closed_ball R Y (p a) r.
have H_CA : H `<=` CA.
  move=> z hz.
  have dist : mdist a (section z) < r := hz.
  have compare : (mdist a (section z))^+2 <= r^+2.
    by rewrite (ler_sqr (mdist_ge0 a (section z)) (ltW r0)); exact: ltW dist.
  rewrite square_distance split_p split_q in compare.
  change (mdist (p a : Y) z <= r).
  rewrite -(ler_sqr (mdist_ge0 (p a : Y) z) (ltW r0)).
  by apply: le_trans _ compare; rewrite lerDl sqr_ge0.
pose LL := measure_restrict L CA.
have measure_LL := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R k) CA.
have radon_LL := radon_measure_compact_restriction (@euclidean_lebesgue_is_measure R k)
  (@euclidean_lebesgue_radon R k) (@euclidean_closed_metric_ball_compact R k (p a) r).
pose tau := @measure_scale R Y m%:R LL.
have measure_tau := @measure_scale_is_measure R Y LL m%:R measure_LL positive_m.
have regular_tau := @measure_scale_borel_regular R Y LL measure_LL m%:R
  positive_m (radon_borel_regular measure_LL radon_LL).
have finite_tau : (tau setT < +oo)%E.
  apply: (measure_scale_finite measure_LL positive_m _).2.
  rewrite /LL /measure_restrict setIT.
  exact: (@radon_compact_finite R Y L (@euclidean_lebesgue_radon R k) CA
    (@euclidean_closed_metric_ball_compact R k (p a) r)).
have radon_tau := @structure_euclidean_finite_borel_radon R k tau measure_tau regular_tau finite_tau.
have rhoE (C : set Y) : C `<=` H -> rho C = mass C.
  move=> C_H; rewrite /rho /measure_pushforward /measure_restrict /J.
  congr (mu _); apply/seteqP; split=> z.
  - by move=> [[_ qz] pz].
  - move=> [pz qz]; split; last exact: pz.
    split; last exact: qz.
    have s_eq : section (p z) = z by rewrite -[y]qz join_cancel.
    have hz : U z by have h := C_H _ pz; change (U (section (p z))) in h; rewrite s_eq in h.
    exact: ltW hz.
have tauE (C : set Y) : C `<=` H -> tau C = (L C*(m%:R)%:E)%E.
  by move=> C_H; rewrite /tau /measure_scale /LL (measure_restrict_subset_value _ (subset_trans C_H H_CA)) muleC.
have same_local (z : Y) : H z -> exists W : set Y, W z /\
    (open W /\ forall C, C `<=` W -> rho C = tau C).
  move=> hz.
  have [W [open_W Wz W_H law]] := local z hz.
  exists W; split; first exact Wz.
  split; first exact open_W.
  by move=> C C_W; rewrite (rhoE C (subset_trans C_W W_H)) (tauE C (subset_trans C_W W_H)); exact: law.
have same := @menne_flat_layer_slice_glue R Y rho tau H measure_rho radon_rho measure_tau radon_tau open_H same_local.
move=> A A_S.
pose C := p_inner @` A.
have C_H : C `<=` H.
  move=> z [x Ax <-].
  have [x_U x_q] := A_S x Ax.
  by change (U (j (p x) y)); rewrite -[y]x_q join_cancel.
have A_E : A = (p @^-1` C) `&` (q @^-1` [set y]).
  apply/seteqP; split=> z.
  - move=> in_A; split; first by exists z.
    exact: (A_S z in_A).2.
  - move=> [[x Ax px_pz] qz_y].
    have qx_y := (A_S x Ax).2.
    have same_z : z = x by rewrite -{1}(join_cancel z) -{1}(join_cancel x) -px_pz qz_y qx_y.
    by rewrite same_z.
have h := same C C_H.
rewrite (rhoE C C_H) (tauE C C_H) in h.
rewrite A_E (@menne_flat_layer_slice_hausdorff R k l p q j split_p split_q join_cancel square_distance y C).
by rewrite h muleC.
Qed.

End FlatLayerWholeSliceMass.
