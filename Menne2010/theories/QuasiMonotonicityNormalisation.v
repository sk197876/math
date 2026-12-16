(** Menne (2010), proof of Lemma 3.9, p. 384.
    Translate and dilate a counterexample to the unit ball.
    The variation and tilt bounds scale with the mass bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  CoveringFamilyUP MetricClosedBalls MetricSubsetBackground EuclideanBallVolume RealPower
  CompactSupportFunctionUP DaniellSpacePushforward EquivariantPushforward HomeomorphismUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalVarifoldSimilarity AllardRadialTranslation AllardCompactnessStatement AllardWeakTopology.
From Menne2010 Require Import MultilayerStatements ConeLowerBoundProof QuasiMonotonicityCentred
  QuasiMonotonicityVariationBound QuasiMonotonicitySmallTilt.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section QuasiMonotonicityNormalisation.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation G := (projection_grassmann R m k.+1).
Local Notation GB := (grassmann_bundle R m k.+1).
Local Notation pi := (@grassmann_bundle_point R m k.+1).
Local Notation B1 := (@metric_open_ball R X (0:X) 1).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation KC W := (@compactly_supported_continuous_functions R (L W)).
Local Notation weight W V := (@local_varifold_weight R m k.+1 W V).
Local Notation variation W V := (@allard_local_total_first_variation R m k.+1 W V).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation exponent := (1-k.+1%:R^-1).

Theorem menne_3_9_counterexample_normalisation (M epsilon D : R) (a : X) (r rho : R)
    (V : set (L (metric_open_ball a r)) -> \bar R) :
  0 <= M -> 0 < epsilon -> 0 < r -> 0 <= D -> (forall S T : G, mdist S T <= D) ->
  @menne_3_9_data R k l a r M epsilon V ->
  ((M*omega*rho^+k.+1)%:E < weight (metric_open_ball a r) V (metric_closed_ball a rho))%E ->
  exists (T : G) (V' : set (L B1) -> \bar R),
    is_local_integral_varifold V' /\ (weight B1 V' B1 <= (M*omega)%:E)%E /\
    (variation B1 V' B1 <= (epsilon*real_power (M*omega) exponent)%:E)%E /\
    (forall F, KC B1 F -> (forall z, 0 <= F z <= 1) ->
      radon_value V' (fun z => F z * mdist T (set_val z).2) <= epsilon*(M*omega+D)) /\
    ((M*omega*(rho/r)^+k.+1)%:E < weight B1 V' (metric_closed_ball (0%R:X) (rho/r)))%E.
Proof.
move=> M0 eps0 r0 D0 diameter [[integral_V _] [mass small]] bad.
pose W := metric_open_ball a r.
pose mu := weight W V.
have is_V := integral_V.1.
have mass0 : 0 <= M*omega := mulr_ge0 M0 (ltW (euclidean_unit_ball_volumeE R k.+1).2).
have cap0 : 0 <= M*omega*r^+k.+1 := mulr_ge0 mass0 (exprn_ge0 _ (ltW r0)).
have var_bound := @menne_3_9_ball_variation_bound R k l a r V epsilon (M*omega*r^+k.+1)
  r0 is_V (ltW eps0) cap0 mass (ltac:(by move=> t ht; have [T given] := small t ht; exact: given.1)).
have [T tilt_bound] := @menne_3_9_ball_tilt_bound R k l a r D D0 diameter V epsilon (M*omega*r^+k.+1)
  r0 is_V eps0 mass (ltac:(by move=> t ht; have [T given] := small t ht; exists T; exact: given.2)).
pose c := r^-1.
have c0 : 0 < c by rewrite invr_gt0.
have cr : c*r = 1 by rewrite mulVf ?gt_eqF.
have cr_k : c^+k.+1*r^+k.+1 = 1 by rewrite -exprMn cr expr1n.
have power0 : 0 < c^+k.+1 := exprn_gt0 k.+1 c0.
pose f := allard_similarity c a.
have f_a : f a = 0 by rewrite /f /allard_similarity subrr scaler0.
have distance (x y : X) : mdist (f x : X) (f y : X) = c*mdist x y := allard_similarity_distance a c0 x y.
have scale_lt (u v : R) : (c*u < v) = (u < r*v).
  by rewrite -(ltr_pM2l r0) mulrA (mulrC r c) cr mul1r.
have scale_le (u v : R) : (c*u <= v) = (u <= r*v).
  by rewrite -(ler_pM2l r0) mulrA (mulrC r c) cr mul1r.
have image_W (x : X) : B1 (f x) <-> W x.
  by rewrite /W /metric_open_ball /= -f_a distance scale_lt mulr1.
have open_B1 := @metric_open_ball_open R X 0 1.
have pre_B1 : f @^-1` B1 = W by apply/seteqP; split=> x /image_W.
pose V' := allard_local_similarity image_W V.
have weight_V' A : weight B1 V' A = ((c^+k.+1)%:E * mu (f @^-1` A))%E :=
  allard_local_similarity_weight image_W V A.
exists T, V'; split.
- exact: (@allard_local_similarity_integral R m k.+1 c a c0 W B1 image_W open_B1 V integral_V).
split.
- rewrite weight_V' pre_B1.
  apply: le_trans (lee_wpmul2l _ mass) _; first by rewrite lee_fin ltW.
  rewrite -EFinM lee_fin.
  have -> : c^+k.+1*(M*omega*r^+k.+1) = M*omega*(c^+k.+1*r^+k.+1) by ring.
  by rewrite cr_k mulr1.
split.
- apply: le_trans (@allard_local_similarity_variation R m k.+1 c a c0 W B1 image_W open_B1 V B1 is_V open_B1) _.
  rewrite pre_B1.
  apply: le_trans (lee_wpmul2l _ var_bound) _; first by rewrite lee_fin divr_ge0 ?ltW.
  rewrite -EFinM lee_fin (menne_power_scaling (ltn0Sn k) mass0 r0).
  have -> : c^+k.+1/c*(epsilon*(real_power (M*omega) exponent*r^+k)) =
      epsilon*real_power (M*omega) exponent*(c^+k.+1/c*r^+k) by ring.
  have c_neq0 : c != 0 by rewrite gt_eqF.
  have scale_variation : c^+k.+1/c*r^+k = 1 :=
    @menne_scale_identity R k.+1 c r (ltn0Sn k) cr c_neq0.
  by rewrite scale_variation mulr1.
split.
- move=> F compact_F unit_F.
  have compact_product := @menne_tilt_product_compact R k.+1 l T B1 F compact_F.
  rewrite (allard_local_similarity_radon_value c0 image_W is_V compact_product).
  pose h := @allard_local_similarity_map R m k.+1 c a W B1 image_W.
  have homeomorphism := allard_local_similarity_homeomorphism k.+1 c0 image_W.
  have compact_Fh : KC W (F \o h).
    exact: (@compactly_supported_compose R (L W) (L B1) h (homeomorphism_continuous homeomorphism)
      (homeomorphism_with_inverse_proper homeomorphism) F compact_F).
  have bound := @menne_local_tilt_radon_bound R k.+1 l T W V (F \o h) is_V compact_Fh (fun z => unit_F (h z)).
  have finite_bound := le_trans bound tilt_bound.
  rewrite lee_fin in finite_bound.
  apply: le_trans (@ler_wpM2l R (c^+k.+1) (ltW power0) _ _ finite_bound) _.
  have -> : c^+k.+1*(epsilon*(M*omega*r^+k.+1+D*r^+k.+1)) =
    epsilon*(M*omega+D)*(c^+k.+1*r^+k.+1) by ring.
  by rewrite cr_k mulr1.
- have rule : f @^-1` metric_closed_ball (0:X) (rho/r) = metric_closed_ball a rho.
    by apply/seteqP; split=> z; rewrite /metric_closed_ball /= -f_a distance scale_le
      mulrCA mulfV ?gt_eqF // mulr1.
  rewrite (weight_V' (metric_closed_ball (0:X) (rho/r))) rule.
  have scaled : ((c^+k.+1)%:E * (M*omega*rho^+k.+1)%:E <
      (c^+k.+1)%:E * mu (metric_closed_ball a rho))%E.
    by rewrite lte_pmul2l ?fin_numE ?lte_fin.
  have equality : c^+k.+1*(M*omega*rho^+k.+1) = M*omega*(rho/r)^+k.+1.
    by rewrite exprMn -/c; ring.
  by move: scaled; rewrite -EFinM equality.
Qed.

End QuasiMonotonicityNormalisation.
