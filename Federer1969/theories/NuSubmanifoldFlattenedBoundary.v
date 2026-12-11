(** Federer (1969), 4.1.31(2), pp. 389–390, and 4.2.26, p. 432.
    After straightening a balanced lift, cut it on a ball in the
    straight chart and apply the affine-plane boundary comparison. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology constructive_ereal.
From Federer Require Import HilbertFormCompactness
  Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  AffineSubspaceSpace AffinePlaneNonexpandingSection
  AffinePlaneCurrentRestriction CurrentSpaces CurrentBoundary
  CurrentBoundarySupport CurrentFiniteMassRepresentation
  CurrentSupportLinearUnion
  FlatCurrentsUP IntegralCurrentInclusions IntegralCurrentUnionInclusions
  FlatChainsModNuCongruence CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzPushforwardBoundary
  CurrentFlatSupportSectionRecovery LipschitzUP LipschitzBasic
  BoundaryRectifiabilityBallSlice NormalTopCoefficient
  NuRepresentativeDefinition NuRepresentativePlaneRestriction
  NuSubmanifoldModularSupportImage NuSubmanifoldModularSupportLocal
  NuSubmanifoldClosedBallCut NuSubmanifoldPlaneBoundary.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldFlattenedBoundary.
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
Local Notation sptNu d h := (@nu_support R h2 d (F d) h nu j).
Local Notation Img := (fun (_ : X n) (_ : True) => (Logic.I : True)).
Local Notation Push p f hf := (@CurrentFlatLipschitzPushforward.value R h2
  n n p (F n) (F n) (hF n) (hF n) f Img hf).
Hypothesis hTop : forall (P : C m (hF m)) (x : X m),
  Bal m (hF m) P -> ~ sptNu m (hF m) (bd m (hF m) P) x ->
  ~ spt m (hF m) j (bd m (hF m) P) x.

(** Source for [nu_submanifold_cut_boundary_avoidance]:
    The closed cut of a balanced current on a straightened ball
    retains the modular boundary germ. The affine comparison gives
    absence of the ordinary boundary there. *)
Lemma nu_submanifold_cut_boundary_avoidance (P : C n (hF n))
    (a : X n) (r : R) (A : set (XT n)) :
  Bal n (hF n) P -> 0 < r -> A a ->
  @is_affine_subspace_dim R (X n) m A ->
  (forall y, NX n (y - a) <= r -> spt n (hF n) m P y -> A y) ->
  ~ sptNu n (hF n) (bd n (hF n) P) a -> ~ spt n (hF n) j (bd n (hF n) P) a.
Proof.
have eh : hF n = @normal_top_base_interior R n := Prop_irrelevance _ _.
move: P; rewrite eh=> P hPB hr ha hA hSup hNo.
pose hB := @normal_top_base_interior R n.
pose D := [set y : XT n | ball_distance a y <= r].
pose hD := @nu_submanifold_closed_ball_closed R n a r.
have hPM := (rectifiable_current_is_flat_finite_mass hPB.1).2.
have hPR := current_finite_mass_representation hPM.
pose Q := @nu_closed_restriction R h2 n m P hPR D hD.
have hQB := (@nu_closed_restriction_representative R h2 n m P hPR D hD
  nu hPB).1.
have hQS : spt n hB m Q `<=` A.
  apply: (@nu_submanifold_ball_cut_support R h2 n m a r P hPR A).
  - exact: affine_plane_own_norm_closed hA.
  by move=> y [hy hY]; exact: hSup y hy hY.
have hOrd : ~ spt n hB m (P - Q) a.
  move=> hBad.
  apply: (@nu_submanifold_ball_cut_germ R h2 n m a r P hPR a hBad).
  by rewrite /= /ball_distance subrr inner_norm0.
have hBdOrd : ~ spt n hB j (bd n hB P - bd n hB Q) a.
  move=> hBad; apply: hOrd.
  apply: (@current_boundary_support_subset R h2 n j (F n) hB (P - Q)).
  by rewrite raddfB.
have hPI := nu_global_boundary_integral_flat
  (rectifiable_current_is_integral_flat hPB.1).
have hQI := nu_global_boundary_integral_flat
  (rectifiable_current_is_integral_flat hQB.1).
have hQNo : ~ sptNu n hB (bd n hB Q) a := fun hAt => hNo
  ((@nu_submanifold_modular_support_local R h2 n nu j (F n) hB
    (bd n hB P) (bd n hB Q) a hPI hQI hBdOrd).2 hAt).
have hAvoid (h : forall x, F n x -> norm_domain_interior (NX n) (F n) x)
    (Y : C n h) : Bal n h Y -> spt n h m Y `<=` A ->
    ~ sptNu n h (bd n h Y) a -> ~ spt n h j (bd n h Y) a.
  have eH : h = hF n := Prop_irrelevance _ _.
  subst h; move=> hYB hYS hYNo.
  have [f [g [_ [_ [hgf [hRange [hIso hNon]]]]]]] :=
    @affine_plane_nonexpanding_section_exists R n m A hA.
  have hL : @is_metric_lipschitz_bound R (XT m) (XT n) (F m) f 1.
    split; first exact: ler01.
    by move=> x y _ _; rewrite !real_norm_metric_distanceE mul1r hIso.
  have hG : @is_metric_lipschitz_bound R (XT n) (XT m) (F n) g 1.
    split; first exact: ler01.
    by move=> x y _ _; rewrite !real_norm_metric_distanceE mul1r hNon.
  pose hf := metric_lipschitz_is_local (metric_lipschitz_of_bound hL).
  pose hg := metric_lipschitz_is_local (metric_lipschitz_of_bound hG).
  have hYF := integral_flat_current_is_flat
    (rectifiable_current_is_integral_flat hYB.1).
  apply: (@nu_submanifold_plane_boundary_avoidance R h2 n j nu hTop
    f g hf hg hgf hIso hG Y hYF a hYB _ _ hYNo).
  - by move=> y hy; have [x e] := (hRange y).2 (hYS y hy); exists x.
  by have [x e] := (hRange a).2 ha; exists x.
have hQBd := @hAvoid hB Q hQB hQS hQNo.
have e : bd n hB P = bd n hB Q + (bd n hB P - bd n hB Q)
  by rewrite addrCA subrr addr0.
move=> hAt; rewrite e in hAt.
have hUnion := @current_support_linear_union R h2 n j (F n) hB 1
  (bd n hB Q) (bd n hB P - bd n hB Q).
rewrite scale1r in hUnion.
by case: (hUnion a hAt)=> [hA'|hD']; [exact: hQBd hA'|exact: hBdOrd hD'].
Qed.
End NuSubmanifoldFlattenedBoundary.
