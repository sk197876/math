(** Federer (1969), 4.1.31(2), pp. 389–390, and 4.2.26, p. 432.
    A modular current with no extraneous local support has an
    ordinary balanced constancy patch wherever its modular
    boundary is absent. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  MetricOpenShrinking MetricClosedBalls HilbertFormCompactness
  NormBoundedLinearTopology CurrentSpaces CurrentBoundary
  CurrentBoundarySupport CurrentSupportAgreement CurrentWholeSupportClosed
  CurrentSupportLinearUnion CurrentSupportNegate
  CurrentCoefficientNorms CurrentFiniteMassRepresentation
  IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions IntegralCurrentLocalClasses
  FlatChainsModNuCongruence FlatChainsModNuSplit FlatChainsModNuSliceLimit
  NuDeformationMassZero NuDeformationApproximationSupportTube
  EuclideanSubmanifoldUP SubmanifoldOpenRestriction SubmanifoldOrientationUP
  SubmanifoldLocalConstancy
  SubmanifoldConstancyPatchUP BoundaryRectifiabilityBallSlice
  NormalTopCoefficient NuSubmanifoldModularSupportLocal
  NuRepresentativeDefinition NuRepresentativePlaneRestriction
  NuClosureRepresentativeIndex NuSubmanifoldModularGerms
  NuSubmanifoldChartRectifiableGerm NuSubmanifoldOddLocal
  NuSubmanifoldClosedBallCut NuSubmanifoldCurvedBoundary.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldBalancedPatch.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j nu : nat.
Local Notation m := j.+1.
Local Notation X d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hNX d)).
Local Notation F d := (@setT (X d)).
Local Notation hF d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (NX d) x).
Local Notation C d h := (@current_space R h2 d (F d) h m).
Local Notation Bal d h := (@nu_representative R h2 d (F d) h nu m).
Local Notation bd d h := (@current_boundary R h2 d j (F d) h).
Local Notation spt d h p := (@current_support R h2 d (F d) h p).
Local Notation sptNu d h p := (@nu_support R h2 d (F d) h nu p).
Local Notation VT :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation NF := (NX n).
Hypothesis hTop : forall (P : C m (hF m)) (x : X m),
  Bal m (hF m) P -> ~ sptNu m (hF m) j (bd m (hF m) P) x ->
  ~ spt m (hF m) j (bd m (hF m) P) x.

(** Source for [nu_submanifold_balanced_patch_exists]:
    The closed cut of a local balanced lift can be used as an
    ordinary patch witness as on p. 390. Keep the chosen patch
    neighbourhood in a prescribed open part of the original U. *)
Theorem nu_submanifold_balanced_patch_exists (T : C n (hF n))
    (B V : set (XT n)) (b : X n) :
  (0 < nu)%N -> @is_integral_flat_current R h2 n (F n) (hF n) m T ->
  @is_euclidean_submanifold R n m 1%N B -> B b -> open V -> V b ->
  sptNu n (hF n) m T `&` V `<=` B -> ~ sptNu n (hF n) j (bd n (hF n) T) b ->
  exists (S : C n (hF n)) (Q : set (XT n)) (p : R)
    (eta : set_type Q -> VT), Bal n (hF n) S /\
    (spt n (hF n) m S `<=` V) /\ (Q `<=` V) /\
    (forall x, Q x -> ~ sptNu n (hF n) m (T - S) x) /\
    @is_submanifold_constancy_patch R h2 n j (F n) (hF n) B S b Q p eta.
Proof.
move=> hNu hTI hB hb hV hbV hSup hNo.
have [r [hr hRad]] := @metric_open_contains_closed_ball R (XT n) V b hV hbV.
have hVBall x : NF (x - b) <= r -> V x.
  move=> hx; apply: hRad.
  change (NF (b - x) <= r).
  by rewrite (@real_seminorm_subtract R (X n) NF (hNX n).1 b x).
have [Y [hYR hYNo]] := @nu_submanifold_chart_rectifiable_germ R h2 n m nu
  T B b r hTI hB hb hr (fun x hx hXT => hSup x (conj hXT (hVBall x hx))).
have [P [hPB hYP]] := @nu_closure_balance_congruent R h2 n nu m Y hNu hYR.
have hDP := @nu_congruent_sub R h2 n (F n) (hF n) nu m T T Y P
  (@nu_deformation_congruent_refl R h2 n (F n) (hF n) nu m T) hYP.
have hPNo : ~ sptNu n (hF n) m (T - P) b.
  by rewrite -(@nu_submanifold_modular_support_congruent R h2 n nu m
    (F n) (hF n) (T - Y) (T - P) hDP).
have hPI := rectifiable_current_is_integral_flat hPB.1.
have hDPI := nu_gif_sub hTI hPI.
have hKP := @nu_deformation_support_compact R h2 n (F n) (hF n)
  nu m (T - P) hDPI.
pose W := V `&` ~` sptNu n (hF n) m (T - P).
have hW : open W := openI hV (closed_openC
  (compact_closed (@metric_hausdorff R (XT n)) hKP)).
have hbW : W b by split.
have hPS := @nu_submanifold_own_balanced_support R h2 n nu m (hF n) P hNu hPB.
have hPW x : W x -> spt n (hF n) m P x -> B x.
  move=> [hXV hXD] hXP; apply: hSup; split; last exact hXV.
  exact: ((nu_submanifold_modular_avoid_agreement hXD).2 (hPS x hXP)).
have [s [hs hWBall]] := @metric_open_contains_closed_ball R (XT n)
  W b hW hbW.
have hSptB x : NF (x - b) <= s -> spt n (hF n) m P x -> B x.
  move=> hX; apply: hPW; apply: hWBall.
  change (NF (b - x) <= s).
  by rewrite (@real_seminorm_subtract R (X n) NF (hNX n).1 b x).
have hBOrd : ~ spt n (hF n) j (bd n (hF n) P) b.
  apply: (@nu_submanifold_curved_boundary_avoidance R h2 n j nu hTop
    P B b s hNu hPB hB hb hs hSptB).
  have hBD := @nu_submanifold_modular_avoid_boundary R h2 n nu
    (F n) (hF n) j (T - P) b hDPI hPNo.
  rewrite raddfB in hBD.
  move=> hAt; apply: hNo.
  exact: (nu_submanifold_modular_avoid_agreement hBD).2 hAt.
pose Z := W `&` ~` spt n (hF n) j (bd n (hF n) P).
have hZ : open Z := openI hW (closed_openC
  (@current_whole_support_closed R h2 n j (hF n) (bd n (hF n) P))).
have hbZ : Z b by split.
have [t [ht hZBall]] := @metric_open_contains_closed_ball R (XT n)
  Z b hZ hbZ.
pose D := [set x : XT n | ball_distance b x <= t].
pose O := [set x : XT n | ball_distance b x < t].
have hDO : D `<=` Z.
  move=> x hx; apply: hZBall.
  change (NF (b - x) <= t).
  by rewrite (@real_seminorm_subtract R (X n) NF (hNX n).1 b x).
have hO : open O := @nu_submanifold_open_ball_open R n b t.
have hbO : O b by rewrite /O /ball_distance /= subrr inner_norm0.
have hOD : O `<=` D by move=> x hx; exact: ltW hx.
pose B' := B `&` O.
have hB' := @euclidean_submanifold_open_restriction R n m 1 B O hB hO.
have hB'b : B' b by split.
pose hBase := @normal_top_base_interior R n.
have hCut (h : forall x, F n x -> norm_domain_interior (NX n) (F n) x)
    (P0 : C n h) : Bal n h P0 -> exists S : C n h, Bal n h S /\
    (spt n h m S `<=` D `&` spt n h m P0) /\ spt n h m (P0 - S) `<=` ~` O.
  have eH : h = hBase := Prop_irrelevance _ _.
  subst h; move=> hP0B.
  have hP0M := (rectifiable_current_is_flat_finite_mass hP0B.1).2.
  have hP0R := current_finite_mass_representation hP0M.
  pose hD := @nu_submanifold_closed_ball_closed R n b t.
  exists (@nu_closed_restriction R h2 n m P0 hP0R D hD).
  split; first exact: (@nu_closed_restriction_representative R h2 n m
    P0 hP0R D hD nu hP0B).1.
  split; last exact: (@nu_submanifold_ball_cut_germ R h2 n m b t P0 hP0R).
  exact: (@nu_submanifold_ball_cut_support R h2 n m b t P0 hP0R _
    (closedI hD (@current_whole_support_closed R h2 n m hBase P0))
    (subset_refl _)).
have [S [hSB [hSptS hPSNear]]] := @hCut (hF n) P hPB.
have hSBI := rectifiable_current_is_integral_flat hSB.1.
have hSBV : spt n (hF n) m S `<=` V.
  by move=> x hx; exact (hDO x (hSptS x hx).1).1.1.
have hSBB : spt n (hF n) m S `<=` B.
  move=> x hx; have [hD hP] := hSptS x hx.
  exact: (hPW x (hDO x hD).1 hP).
have hBDS : spt n (hF n) j (bd n (hF n) S) `<=` F n `\` B'.
  move=> x hx; split; first exact: I.
  move=> [_ hXO].
  have hP0 := (hDO x (hOD x hXO)).2.
  have e : bd n (hF n) S = (-1) *: (bd n (hF n) P - bd n (hF n) S)
      + bd n (hF n) P by rewrite scaleN1r opprB subrK.
  rewrite e in hx.
  have [hD|hB0] := (@current_support_linear_union R h2 n j (F n) (hF n)
    (-1) (bd n (hF n) P - bd n (hF n) S) (bd n (hF n) P) x hx).
  - apply: (hPSNear x _ hXO).
    apply: (@current_boundary_support_subset R h2 n j (F n) (hF n) (P - S)).
    by rewrite raddfB.
  exact: hP0 hB0.
have eExt : spt n (hF n) m S `\` B' = spt n (hF n) m S `&` ~` O.
  apply/seteqP; split=> x [hx hNot]; split=> //.
  - by move=> hxO; apply: hNot; split; [exact: hSBB x hx|exact: hxO].
  by move=> [_ hxO]; apply: hNot.
have hExt : @closed (subspace (F n : set (XT n)))
    (spt n (hF n) m S `\` B').
  rewrite eExt; apply/closed_subspaceP.
  exists (spt n (hF n) m S `&` ~` O).
    exact: closedI (@current_whole_support_closed R h2 n m (hF n) S)
      (open_closedC hO).
  by rewrite setIT.
have [Q [p [eta hPatch]]] := @submanifold_local_constancy_exists R h2 n j
  (F n) (hF n) B' (subsetT _) hB' S
  (locally_integral_flat_current_is_locally_flat
    (global_integral_flat_current_is_local hSBI)) hExt hBDS b hB'b.
have [A [hA [hAb [_ [eQ [J [hJ hAJ]]]]]]] :=
  submanifold_constancy_patch_test_germ hPatch.
have eQ' : B `&` (O `&` A) = Q by rewrite setIA.
have hPatchB : @is_submanifold_constancy_patch R h2 n j (F n) (hF n)
    B S b Q p eta.
  constructor.
  - exact: submanifold_constancy_patch_point hPatch.
  - move=> x hx.
    have hSub := submanifold_constancy_patch_subset hPatch.
    exact: (hSub x hx).1.
  - apply/open_subspaceP; exists (O `&` A); first exact: openI hO hA.
    rewrite setIC eQ'; apply/seteqP; split.
    - move=> x hX; split; first exact hX.
      by move: hX; rewrite -eQ' => hX; exact hX.1.
    by move=> x hx; exact hx.1.
  - exact: submanifold_constancy_patch_connected hPatch.
  - exact: submanifold_constancy_patch_nonnegative hPatch.
  - exact: submanifold_constancy_patch_orientation hPatch.
  exists (O `&` A); split; first exact: openI hO hA.
  split; first by split.
  split; first exact: subsetT _.
  split; first exact eQ'.
  exists J; split; first exact hJ.
  move=> phi hPhi; apply: hAJ; by move=> x hx; exact (hPhi x hx).2.
have hNoSP x : O x -> ~ sptNu n (hF n) m (S - P) x.
  move=> hx hAt.
  apply: (hPSNear x _ hx).
  rewrite -opprB current_support_negate.
  exact: (@federer_4_2_26_support_subset R h2 n (F n) (hF n) nu m
    (S - P) (nu_gif_sub hSBI hPI) x hAt).
exists S, Q, p, eta; split; first exact hSB.
split; first exact hSBV.
split.
- move=> x; rewrite -eQ' => hx.
  exact: (hDO x (hOD x hx.2.1)).1.1.
split; last exact hPatchB.
move=> x; rewrite -eQ' => hx.
have hTX := (hDO x (hOD x hx.2.1)).1.2.
have e : T - S = (T - P) - (S - P)
  by rewrite nu_zmod_swap_sub subrr oppr0 addr0.
rewrite e; exact: nu_submanifold_modular_avoid_sub hTX (hNoSP x hx.2.1).
Qed.
End NuSubmanifoldBalancedPatch.
