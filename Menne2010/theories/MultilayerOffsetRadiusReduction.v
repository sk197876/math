(** Menne (2010), proof of Lemma 3.11, p. 384. Apply Lemma 3.9
    and Remark 3.10 to the restriction to one outer ball before
    shortening the outer radius to the sum of the offset and
    target radii. The mass coefficient increases by at most two. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology normedtype realfun lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanBallVolume MeasureUP MeasureBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalVarifoldOpenRestriction AllardLocalWeightRegularity AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MultilayerStatements ApproximationPreliminaries
  QuasiMonotonicityCentred QuasiMonotonicity MultilayerRadiusNormalisation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerOffsetRadiusReduction.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation G := (projection_grassmann R n k.+1).
Local Notation B a u := (@metric_open_ball R X a u).
Local Notation K a u := (@metric_closed_ball R X a u).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation mu W V := (@local_varifold_weight R n k.+1 W V).
Local Notation variation W V := (@allard_local_total_first_variation R n k.+1 W V).

Theorem menne_3_11_reduce_local_outer_radius (M N lambda : R) :
  0 <= M <= N -> N <= 2*M -> 0 < N -> (forall j : nat, N <> j%:R) ->
  0 < lambda < 1 -> 1/2 <= lambda^+k.+1 ->
  exists epsilon : R, 0 < epsilon /\
  forall (W : set X) (V : set (L W) -> \bar R) (T : G) (a : X) (r d t : R),
  B a r `<=` W -> 0 <= d -> 0 < t -> d+t <= r ->
  is_local_integral_varifold V -> menne_locally_bounded_variation V ->
  (mu W V (B a r) <= (M * omega * r^+k.+1)%:E)%E ->
  (forall p, 0 < p < r -> menne_good_ball (mu W V) (variation W V) (menne_local_tilt T V) epsilon a p) ->
  (mu W V (B a (d+t)) <= (2*M * omega * (d+t)^+k.+1)%:E)%E.
Proof.
move=> /andP[M0 MN] cap_N N0 noninteger lambda_bounds power_lower.
have [epsilon [eps0 bound]] := @menne_3_9 R k l N lambda N0 noninteger lambda_bounds.
exists epsilon; split=> // W V T a r d t ball_W d0 t0 dr integral_V bounded_V mass_V small.
have r0 : 0 < r := lt_le_trans (ltr_wpDl d0 t0) dr.
pose O := B a r.
pose A := @allard_local_open_restrict R n k.+1 W O V.
have open_O := @metric_open_ball_open R X a r.
have weight_A H : mu O A H = mu W V (H `&` O) := @allard_local_open_restrict_weight R n k.+1 W O V H.
have is_V := integral_V.1.
have input : @menne_3_9_data R k l a r N epsilon A.
  split; first split.
  - exact: (allard_local_open_restrict_integral ball_W open_O integral_V).
  - exact: (@menne_open_restrict_bounded_variation R k.+1 l W O ball_W open_O V is_V bounded_V).
  split.
  - rewrite weight_A setIid; apply: le_trans mass_V _.
    rewrite lee_fin -!mulrA; apply: ler_wpM2r MN.
    exact: mulr_ge0 (ltW (@euclidean_unit_ball_volumeE R k.+1).2) (exprn_ge0 _ (ltW r0)).
  - move=> p bounds; exists T.
    have K_O : K a p `<=` O by move=> y near; exact: le_lt_trans near (andP bounds).2.
    rewrite /menne_good_ball weight_A (setIidl K_O)
      (allard_local_open_restrict_variation ball_W open_O is_V K_O)
      (@menne_open_restrict_tilt R k.+1 l W O open_O T V _ is_V K_O).
    exact: small.
apply: (@menne_3_11_reduced_outer_radius_mass R X k.+1 (mu W V) a M N lambda r d t
  (allard_local_weight_is_measure is_V) (andb_true_intro (conj M0 MN)) cap_N lambda_bounds power_lower
  d0 t0 dr mass_V)=> p /andP[p0 p_bound].
have p_r : p < r.
  apply: le_lt_trans p_bound _.
  by rewrite -[r in ltRHS]mul1r ltr_pM2r //; exact: (andP lambda_bounds).2.
have K_O : K a p `<=` O by move=> y near; exact: le_lt_trans near p_r.
by move: (bound a r A r0 input p (andb_true_intro (conj p0 p_bound))); rewrite weight_A (setIidl K_O).
Qed.

End MultilayerOffsetRadiusReduction.

(** Choose the nonintegral coefficient for 3.9 inside the interval
    whose upper endpoint is the mass coefficient used in 3.11. *)
Lemma menne_3_11_nonintegral_mass_coefficient (R : realType) (M : R) :
  0 < M -> exists N : R, M <= N /\ N <= 2*M /\ (forall j : nat, N <> j%:R).
Proof.
move=> M0.
case: (pselect (exists j : nat, M = j%:R))=> [[j equal_M]|nonintegral]; last first.
  exists M; split; first exact: lexx.
  split; first by lra.
  by move=> j equal; apply: nonintegral; exists j.
have j0 : (0 < j)%N by move: M0; rewrite equal_M ltr0n.
rewrite equal_M.
have at_least_one : 1 <= (j%:R:R) by rewrite ler1n.
exists (j%:R+1/2); split; first by rewrite lerDl divr_ge0 ?ler0n.
split; first by lra.
move=> i equal.
have above_j : (j < i)%N by rewrite -(@ltr_nat R) -equal; lra.
have above_successor : (j.+1%:R:R) <= i%:R by rewrite ler_nat.
rewrite -addn1 natrD -equal in above_successor; lra.
Qed.

Lemma menne_3_11_outer_radius_fraction (R : realType) (k : nat) :
  (0 < k)%N -> exists lambda : R, 0 < lambda < 1 /\ 1/2 <= lambda^+k.
Proof.
move=> k0.
have power : continuous (fun x : R^o => (x^+k : R^o)) by move=> x; exact: exprn_continuous.
have starts : (0:R)^+k = 0 by rewrite expr0n (gtn_eqF k0).
have ends : (1:R)^+k = 1 by rewrite expr1n.
have [lambda interval equal] : exists2 lambda : R, lambda \in `[0,1] & lambda^+k = 1/2.
  apply: IVT; first exact: ler01.
  - by apply: continuous_subspaceT=> x; exact: power.
  - rewrite starts ends ge_min le_max; apply/andP; split; apply/orP.
    + by left; lra.
    + by right; lra.
move: interval; rewrite interval.in_itv /= => /andP[lambda0 lambda1].
have nonzero : lambda != 0 by apply/eqP=> z; move: equal; rewrite z starts; lra.
have not_one : lambda != 1 by apply/eqP=> z; move: equal; rewrite z ends; lra.
exists lambda; split; last by rewrite equal.
by rewrite !lt_neqAle eq_sym nonzero not_one lambda0 lambda1.
Qed.
