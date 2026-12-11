(** Allard (1972), end of the proof of 6.3, p. 458.
    Once the good centres carry the weak limit on the
    small ball, their projection fibres bound the total
    mass of the projected varifolds. Comparing with the
    projected limit identifies the integer multiplicity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom NormDifferentialUP LipschitzUP MetricSubsetBackground MetricClosedBalls
  EuclideanClosedBallCompact EuclideanBallVolume HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP
  TopologicalBorel MeasureUP MeasureBasic MeasureRestriction MeasurePushforward MeasureDensity
  MetricDensities PartialFunctionUP SummableRealFunctionUP NonnegativeSum.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement AllardOrthogonalProjectors
  AllardOrthogonalComplement AllardProjectionGapDecomposition AllardWeakTopology
  AllardSplittingLocal AllardDensitySum AllardLocalWeightRegularity
  AllardCompactnessFibreGeometry AllardCompactnessRestrictedLimit AllardCompactnessLocalImageMass
  AllardCompactnessIntegerLimit AllardCompactProjectionImage AllardCompactProjectionWeak
  AllardCompactnessPlaneLimit AllardPlaneDiskVolume AllardPlaneCarrier AllardImageVarifoldMaps.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessFibreLimit.
Variables (R : realType) (n k nu : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation H := (@hausdorff_measure R X k).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation F := [set x : X | P x = x].
Local Notation Tp := (orthogonal_projector_perp P).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation mu W := (@local_varifold_weight R n k U W).
Local Notation cut W A := (@allard_local_base_cut R n k U W A).
Local Notation eta W := (@allard_local_total_first_variation R n k U W).
Variables (V_ : nat -> set L -> \bar R) (V : set L -> \bar R).
Variables (A : nat -> set X) (theta : nat -> X -> nat) (d lambda gamma r : R).
Local Notation s := ((lambda-1)*r).
Local Notation K := (metric_closed_ball (0:X) s).
Local Notation D := (metric_closed_ball (0:X) (lambda*r)).

Theorem allard_6_3_from_good_centres (i0 : nat) :
  (0 < k <= n)%N -> 0 < d -> (nu.-1%:R : R) <= d -> 1 < lambda ->
  0 < gamma -> 0 < r -> lambda^+k.+2*d < (nu%:R : R) ->
  open U -> D `<=` U -> (forall i, is_local_integral_varifold (V_ i)) ->
  allard_local_varifold V ->
  (forall B, V B = (d%:E * @set_varifold R n k F (inc @` B))%E) ->
  (V_ : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L) ->
  (forall i C, compact C -> C `<=` U -> (eta (V_ i) C < +oo)%E) ->
  (forall i, borel_set (A i) /\ A i `<=` interior K) ->
  limn_esup (fun i => mu (V_ i) (K `\` A i)) = 0%E ->
  (forall i, (i0 <= i)%N -> (mu (V_ i) D <= (d*lambda^+k.+1*alpha*r^+k)%:E)%E) ->
  (forall i x, A i x -> 2*N (Tp x) < gamma*r) ->
  (forall i x, A i x -> (0 < theta i x)%N /\
    partial_function_graph (metric_density k (mu (V_ i))) x ((theta i x)%:R)%:E) ->
  (forall i x t, A i x -> 0 < t -> t < r ->
    (r%:E * eta (V_ i) (metric_closed_ball x t) <= gamma%:E * mu (V_ i) (metric_closed_ball x t))%E) ->
  (forall i x t, A i x -> 0 < t -> t < r ->
    (allard_tilt_integral (V_ i) T (metric_closed_ball x t) <= gamma%:E * mu (V_ i) (metric_closed_ball x t))%E) ->
  @allard_6_2_property R n k lambda 1 nu gamma ->
  d = (nu.-1%:R : R) /\ (0 < nu.-1)%N.
Proof.
move=> /andP [k0 kn] d0 lower lambda1 gamma0 r0 strict open_U D_U integral_V_ is_V plane weak
  finite_V_ good lost mass_D thin density small_var small_tilt splitting.
have is_V_ i := (integral_V_ i).1.
have s0 : 0 < s by rewrite mulr_gt0 ?subr_gt0.
have lambda0 := lt_trans ltr01 lambda1.
have upper : d < (nu%:R : R).
  have lambda_power : 1 <= lambda^+k.+2 := @exprn_ege1 R k.+2 lambda (ltW lambda1).
  have comparison := ler_wpM2r (ltW d0) lambda_power.
  by rewrite mul1r in comparison; exact: le_lt_trans comparison strict.
have K_U : K `<=` U.
  move=> x Kx; apply: D_U; apply: le_trans Kx _.
  rewrite mulrBl mul1r; lra.
have compact_K := @euclidean_closed_metric_ball_compact R n 0 s.
have inside_K i : A i `<=` K := subset_trans (good i).2 (@interior_subset X K).
have boundary := @allard_6_3_plane_limit_boundary R n k T U d V k0 plane s s0 K_U.
have [is_restricted weak_restricted] := @allard_6_3_good_restrictions_weak R n k U K V_ V A
  open_U compact_K K_U is_V_ is_V weak (fun i => conj (good i).1 (inside_K i)) boundary lost.
have cut_equal i : measure_restrict (cut (V_ i) K) (pi @^-1` A i) = cut (V_ i) (A i).
  exact: allard_6_3_cut_restrict (inside_K i).
have is_A i : is_varifold (cut (V_ i) (A i)) by rewrite -cut_equal; exact: is_restricted.
have weak_A : ((fun i => cut (V_ i) (A i)) : nat -> allard_weak_space R GB) @ \oo -->
    (cut V K : allard_weak_space R GB).
  have same : (fun i => cut (V_ i) (A i)) =
      (fun i => measure_restrict (cut (V_ i) K) (pi @^-1` A i)).
    by apply: funext=> i; rewrite cut_equal.
  by rewrite same.
have is_K := allard_local_base_cut_varifold is_V compact_K K_U.
pose G := pi @^-1` K.
have compact_G := @grassmann_bundle_point_proper R n k K compact_K.
have carries (W : set L -> \bar R) (B : set X) :
    allard_local_varifold W -> B `<=` K -> cut W B (~` G) = 0%E.
  move=> is_W B_K.
  rewrite /allard_local_base_cut /allard_local_compact_cut /measure_pushforward /measure_restrict.
  have -> : inc @^-1` (pi @^-1` B) `&` inc @^-1` (~` G) = set0.
    by apply/seteqP; split=> z // [Bz not_G]; exfalso; exact: not_G (B_K _ Bz).
  exact: measure_empty is_W.1.
pose W_ i := allard_compact_projection_image T (cut (V_ i) (A i)).
pose W := allard_compact_projection_image T (cut V K).
have is_W_ i : is_varifold (W_ i) := @allard_compact_projection_image_radon R n k T _ G
  (is_A i) compact_G (carries _ _ (is_V_ i) (inside_K i)).
have is_W : is_varifold W := @allard_compact_projection_image_radon R n k T _ G
  is_K compact_G (carries _ _ is_V (@subset_refl X K)).
have projected_weak := @allard_compact_projection_image_weak R n k T G compact_G _ _ is_A is_K
  (fun i => carries _ _ (is_V_ i) (inside_K i)) (carries _ _ is_V (@subset_refl X K)) weak_A.
have volume0 : 0 < alpha*s^+k by rewrite mulr_gt0 ?(euclidean_unit_ball_volumeE R k).2 ?exprn_gt0.
have mass_W := @allard_6_3_plane_projected_mass R n k T U d V k0 plane s s0 is_V K_U.
have mass_bound i : (i0 <= i)%N -> (W_ i setT <= (nu.-1%:R*(alpha*s^+k))%:E)%E.
  move=> ge_i.
  have maximum y := (@allard_6_3_good_projection_fibre R n k nu U (V_ i) T (A i) (theta i)
    d lambda gamma r y d0 lambda1 gamma0 r0 strict open_U (is_V_ i) (finite_V_ i) D_U (inside_K i)
    (mass_D i ge_i) (thin i) (density i) (small_var i) (small_tilt i) splitting).2.2.
  have contract := allard_projector_nonexpansion (orthogonal_projector_idempotent (projection_grassmannP T))
    (orthogonal_projector_symmetric (projection_grassmannP T)).
  have bounded : norm_bounded_linear N N P.
    by exists 1; split=> // x; rewrite mul1r; exact: (contract x).1.
  have lipschitz_P : is_metric_lipschitz setT (P : X -> X).
    exists 1; split; first exact: ltr01.
    split; first exact: ler01.
    by move=> x y _ _; rewrite !inner_metric_distanceE mul1r -linearB; exact: (contract (x-y)).1.
  have target_D x : A i x -> (F `&` K) (P x).
    move=> Ax; split.
    - change (P (P x) = P x); exact: (orthogonal_projector_idempotent (projection_grassmannP T) x).
    have xK : mdist (0:X) x <= s := inside_K i x Ax.
    change (is_true (mdist (0:X) (P x) <= s)).
    rewrite !inner_metric_distanceE !sub0r !inner_normN in xK *.
    exact: le_trans (contract x).1 xK.
  have measure_D : measure_measurable H (F `&` K).
    apply: (borel_regular_borel_measurable (@hausdorff_measure_is_measure R X k)
      (@hausdorff_measure_borel_regular R X k)); apply: closed_borel_set.
    apply: closedI.
    - exact: (@allard_plane_carrier_closed R n k T).
    - exact: (@metric_closed_ball_closed R X (0:X) s).
  have mass := @allard_6_3_local_image_mass_bound R k n n U (V_ i) K (A i) (F `&` K) P (theta i)
    nu.-1%:R kn open_U (integral_V_ i) compact_K K_U (good i).1 (good i).2 (is_A i)
    (fun x Ax => (density i x Ax).2) bounded lipschitz_P target_D measure_D (ler0n R nu.-1) maximum.
  change ((measure_with_density (cut (V_ i) (A i))
    (real_total_integrand (fun z : GB => image_bundle_jacobian (fun _ : E => P) z)) setT
    <= (nu.-1%:R*(alpha*s^+k))%:E)%E).
  rewrite EFinM -(allard_plane_disk_volume T s0).2.
  exact: mass.
exact: (@allard_6_3_projected_mass_integer R n k W_ W d (alpha*s^+k) nu i0
  d0 volume0 lower upper is_W_ is_W projected_weak mass_W mass_bound).
Qed.

End CompactnessFibreLimit.
