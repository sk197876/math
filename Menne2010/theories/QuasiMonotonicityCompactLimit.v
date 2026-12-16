(** Menne (2010), proof of Lemma 3.9, p. 384.
    The normalised counterexamples have bounded mass and vanishing
    variation and tilt. Allard 6.4 and compactness of the Grassmannian
    give a stationary integral limit in the family of Lemma 3.7. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions
  reals ereal topology sequences normedtype normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  CoveringFamilyUP MetricClosedBalls MetricSubsetBackground MetricSubsetSeparability EuclideanBallVolume EllipticCompactSubsequence
  CompactSupportFunctionUP CompactOpenContentUP MeasureUP MeasureBasic MeasurePushforward FlatCompactnessFilters.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalVarifoldSimilarity AllardLocalLimitStationary
  AllardRadonMeasures AllardWeakTopology AllardWeakConvergence AllardCompactnessStatement
  AllardBesicovitchMeasures.
From Menne2010 Require Import ConeLowerBoundLimits ConeLowerBoundProof StationaryLayerLocalCompactness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section QuasiMonotonicityCompactLimit.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation G := (projection_grassmann R m k.+1).
Local Notation GB := (grassmann_bundle R m k.+1).
Local Notation pi := (@grassmann_bundle_point R m k.+1).
Local Notation U := (@metric_open_ball R X (0:X) 1).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation weight := (@local_varifold_weight R m k.+1 U).
Local Notation variation := (@allard_local_total_first_variation R m k.+1 U).
Local Notation KC := (@compactly_supported_continuous_functions R L).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).

Theorem menne_3_9_stationary_limit M (V_ : nat -> allard_weak_space R L)
    (T_ : nat -> G) (b c : nat -> R) B :
  @allard_6_4_statement R m k.+1 -> 0 <= M -> 0 <= B ->
  (forall j, is_local_integral_varifold (V_ j)) ->
  (forall j, (weight (V_ j) U <= (M*omega)%:E)%E) ->
  (forall j, b j <= B /\ (variation (V_ j) U <= (b j)%:E)%E) ->
  (forall j f, KC f -> (forall w, 0 <= f w <= 1) ->
    radon_value (V_ j) (fun w => f w * mdist (T_ j) (set_val w).2) <= c j) ->
  (fun j => (b j : R^o)) @ \oo --> 0 -> (fun j => (c j : R^o)) @ \oo --> 0 ->
  exists (phi : nat -> nat) (T : G) (V : allard_weak_space R L),
    (forall j, (phi j < phi j.+1)%N) /\ @menne_3_7_stationary_local_family R k l T M V /\
    (fun j => V_ (phi j)) @ \oo --> V.
Proof.
move=> compactness M0 B0 integral mass variation_bound tilt_bound b_zero c_zero.
have open_U := @metric_open_ball_open R X 0 1.
have cap0 : 0 <= M*omega := mulr_ge0 M0 (ltW (euclidean_unit_ball_volumeE R k.+1).2).
have capB0 := addr_ge0 cap0 B0.
have is_V_ j : allard_local_varifold (V_ j) := (integral j).1.
have [psi [T [inc_psi _ cvg_T]]] := @metric_compact_sequence_member R G setT T_
  (@projection_grassmann_compact R m k.+1) (fun _ => I).
have cover : U = \bigcup_(j : nat) U.
  by apply/seteqP; split=> x; [move=> Ux; exists 0%N | move=> [j _ Ux]].
have members j : @allard_6_4_set R m k.+1 U (fun _ => U) (fun _ => M*omega+B) (V_ (psi j)).
  split; first exact: integral.
  move=> _; rewrite EFinD.
  have cmp : ((b (psi j))%:E <= B%:E)%E by rewrite lee_fin; exact: (variation_bound (psi j)).1.
  exact: leeD (mass (psi j)) (le_trans (variation_bound (psi j)).2 cmp).
have [xi [V [inc_xi [integral_V _] weak tests]]] := @allard_6_4_sequential R m k.+1
  compactness U (fun _ => U) (fun _ => M*omega+B)
  open_U (fun _ => open_U) (fun _ => @subset_refl X U) cover (fun _ => capB0)
  (fun j => V_ (psi j)) members.
pose phi := psi \o xi.
have inc_phi j : (phi j < phi j.+1)%N.
  exact (@homo_ltn nat psi (fun a b => (a < b)%N)
    (fun _ _ _ ab bc => ltn_trans ab bc) inc_psi _ _ (inc_xi j)).
have div_phi := menne_increasing_cvg inc_phi.
have cvg_b := cvg_comp phi (fun j => (b j : R^o)) div_phi b_zero.
have cvg_c := cvg_comp phi (fun j => (c j : R^o)) div_phi c_zero.
have cvg_planes := cvg_comp xi (fun j => T_ (psi j)) (menne_increasing_cvg inc_xi) cvg_T.
have cvg_dist := menne_grassmann_distance_cvg cvg_planes.
have is_V := integral_V.1.
have stationary := @menne_local_limit_stationary R m k.+1 U
  (fun j => V_ (phi j)) V (fun j => b (phi j)) (fun j => is_V_ (phi j)) is_V
  tests cvg_b (fun j => (variation_bound (phi j)).2).
have cvg_tilt : (fun j => (c (phi j) + mdist T (T_ (phi j)) * (M*omega) : R^o)) @ \oo --> 0.
  suff sum_cvg : (fun j => (c (phi j) + mdist T (T_ (phi j)) * (M*omega) : R^o)) @ \oo -->
      (0+0*(M*omega) : R^o) by move: sum_cvg; rewrite mul0r addr0.
  exact (cvgD cvg_c (cvgM cvg_dist (cvg_cst (M*omega)))).
have plane := @menne_local_flat_planes R m k.+1 U V T
  (fun j => c (phi j) + mdist T (T_ (phi j)) * (M*omega)) (fun j => V_ (phi j))
  open_U is_V tests cvg_tilt (fun j f => @menne_moving_tilt_bound R k.+1 l T (T_ (phi j))
    (V_ (phi j)) (c (phi j)) (M*omega) f (is_V_ (phi j)) (mass (phi j)) (tilt_bound (phi j))).
have total W : weight W U = W setT.
  rewrite /local_varifold_weight varifold_weightE /allard_local_to_ambient /measure_pushforward.
  congr (W _); apply/seteqP; split=> // z _; exact: set_valP z.
have radon (W : set L -> \bar R) : allard_local_varifold W -> is_allard_radon_measure W.
  by move=> [measure regular]; exact: allard_2_6_2_federer_to_allard measure regular.
have [D [countable_D dense_D]] := @metric_subset_separable R GB (pi @^-1` U)
  (@grassmann_bundle_separable R m k.+1).
have [lower _] := (@allard_2_6_2_c R L D countable_D dense_D
  (@allard_local_bundle_locally_compact R m k.+1 U open_U)
  (fun j => V_ (phi j)) V (fun j => radon _ (is_V_ (phi j))) (radon _ is_V)).1 weak.
have limit_mass := lower setT openT.
have bounded_mass i : (V_ (phi i) setT <= (M*omega)%:E)%E by rewrite -total; exact: mass.
have bound : (V setT <= (M*omega)%:E)%E.
  apply: le_trans limit_mass _.
  by apply: limn_einf_le_frequently=> i; exists i=> //; exact: bounded_mass.
by exists phi, T, V; split=> //; split=> //; split.
Qed.

End QuasiMonotonicityCompactLimit.
