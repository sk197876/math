(** Menne (2010), Lemma 3.9, p. 384.
    Restrict to concentric balls to iterate the estimate at
    radii between lambda squared and lambda times the outer radius. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  CoveringFamilyUP MetricClosedBalls MetricSubsetBackground EuclideanBallVolume ExtendedPositivePower MeasureBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalFirstVariation AllardLocalWeightRegularity AllardLocalVarifoldOpenRestriction.
From Menne2010 Require Import MultilayerStatements ApproximationPreliminaries QuasiMonotonicityIteration.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section QuasiMonotonicityCentred.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation G := (projection_grassmann R m k.+1).
Local Notation GB := (grassmann_bundle R m k.+1).
Local Notation pi := (@grassmann_bundle_point R m k.+1).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation weight W V := (@local_varifold_weight R m k.+1 W V).
Local Notation variation W V := (@allard_local_total_first_variation R m k.+1 W V).

Definition menne_3_9_data (a : X) (r M epsilon : R) (V : set (L (metric_open_ball a r)) -> \bar R) :=
  let W := metric_open_ball a r in
  (is_local_integral_varifold V /\ menne_locally_bounded_variation V) /\
  (weight W V W <= (M*omega*r^+k.+1)%:E)%E /\
  forall rho, 0 < rho < r -> exists T : G,
    menne_good_ball (weight W V) (variation W V) (menne_local_tilt T V) epsilon a rho.

Theorem menne_3_9_from_annular_estimate M lambda epsilon :
  0 < lambda < 1 ->
  (forall (a : X) r (V : set (L (metric_open_ball a r)) -> \bar R),
    0 < r -> @menne_3_9_data a r M epsilon V ->
    forall rho, lambda^+2*r <= rho <= lambda*r ->
      (weight (metric_open_ball a r) V (metric_closed_ball a rho) <= (M*omega*rho^+k.+1)%:E)%E) ->
  forall (a : X) r (V : set (L (metric_open_ball a r)) -> \bar R),
    0 < r -> @menne_3_9_data a r M epsilon V ->
    forall rho, 0 < rho <= lambda*r ->
      (weight (metric_open_ball a r) V (metric_closed_ball a rho) <= (M*omega*rho^+k.+1)%:E)%E.
Proof.
move=> lambda_range annulus a r V r0 [[integral_V bounded_V] [mass_V small]].
pose O := @metric_open_ball R X a.
pose K := @metric_closed_ball R X a.
pose W := O r.
pose mu := weight W V.
pose P t := (mu (K t) <= (M*omega*t^+k.+1)%:E)%E.
have is_V := integral_V.1.
have measure_mu := allard_local_weight_is_measure is_V.
have base : P r.
  have same : mu (K r) = mu W.
    rewrite /mu !allard_local_weightE.
    congr (V _); apply/seteqP; split=> // z _.
    - exact: set_valP z.
    - exact: ltW (set_valP z).
  by rewrite /P same.
apply: (@menne_3_9_radial_iteration R P lambda r lambda_range r0 base)=> t t0 tr bound_t rho rho_range.
pose Wt := O t.
have open_Wt := @metric_open_ball_open R X a t.
have Wt_W : Wt `<=` W by move=> x near; exact: lt_le_trans near tr.
pose Vt := @allard_local_open_restrict R m k.+1 W Wt V.
have weight_agree A : A `<=` Wt -> weight Wt Vt A = mu A.
  exact: (@allard_local_open_restrict_weight_agree R m k.+1 W Wt V A).
have data : @menne_3_9_data a t M epsilon Vt.
  split; first split.
  - exact: (@allard_local_open_restrict_integral R m k.+1 W Wt Wt_W open_Wt V integral_V).
  - exact: (@menne_open_restrict_bounded_variation R k.+1 l W Wt Wt_W open_Wt V is_V bounded_V).
  split.
  - have subset : Wt `<=` K t by move=> x near; exact: ltW near.
    rewrite (weight_agree Wt (fun _ hx => hx)).
    exact: (le_trans (@measure_mono R X mu measure_mu Wt (K t) subset) bound_t).
  - move=> s /andP[s0 st].
    have small_s : 0 < s < r by rewrite s0 (lt_le_trans st tr).
    have [T given] := small s small_s.
    have Kt : K s `<=` Wt by move=> x near; exact: le_lt_trans near st.
    exists T; rewrite /menne_good_ball (weight_agree _ Kt).
    rewrite (allard_local_open_restrict_variation Wt_W open_Wt is_V Kt)
      (menne_open_restrict_tilt open_Wt T is_V Kt).
    exact: given.
have [_ lambda1] := andP lambda_range.
have rho_t : rho < t by apply: le_lt_trans (andP rho_range).2 _; rewrite -[t in ltRHS]mul1r ltr_pM2r.
have arc : K rho `<=` Wt by move=> x near; exact: le_lt_trans near rho_t.
have bound := annulus a t Vt t0 data rho rho_range.
by rewrite (weight_agree _ arc) in bound.
Qed.

End QuasiMonotonicityCentred.
