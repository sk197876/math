(** Federer (1969), 4.3.18, p. 459. The projection of an
    analytic chain supported on the time-zero plane is
    an analytic chain in the spatial coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormBoundedLinearTopology EuclideanHomOperator HomSpaceTopology
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity SmoothCompactSet
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentWholeSupportClosed
  CurrentProperSupport CurrentProperSupportRestriction CurrentLipschitzPushforwardSealed
  CurrentLipschitzPushforwardBasic CurrentLipschitzPushforwardBoundary CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed FlatCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentUnionInclusions IntegralCurrentLocalClasses
  FlatChainsModNuPushforward CurrentTangentImageGerm MapSliceLocalFlat
  AnalyticSetLocalDepth AnalyticChainUP AnalyticChainGroup
  AnalyticChainCompactBallGerm AnalyticLinearSectionDepth.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainLinearSectionImage.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n p : nat.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation T i := (real_norm_metric_space (hN i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i m := (@current_space R h2 i (Full i) (hFull i) m).
Local Notation spt i m := (@current_support R h2 i (Full i) (hFull i) m).
Local Notation Ana i m := (@is_analytic_chain R h2 i (Full i) (hFull i) m).
Local Notation Flat i m := (@is_flat_current R h2 i m (Full i) (hFull i)).
Local Notation Loc i m := (@is_locally_flat_current R h2 i m (Full i) (hFull i)).
Local Notation LocalIF i m := (@is_locally_integral_flat_current R h2 i (Full i) (hFull i) m).
Local Notation IF i m := (@is_integral_flat_current R h2 i (Full i) (hFull i) m).
Local Notation bd i m := (@current_boundary R h2 i m (Full i) (hFull i)).
Variables (e : Hom (X n) (X p)) (q : Hom (X p) (X n)).
Hypothesis hE : forall x, q (e x) = x.
Local Notation Range := (fun (_ : X p) (_ : True) => (Logic.I : True)).
Local Notation Proper m P := (@is_current_proper_on_support R h2 p n m
  (Full p) (hFull p) (Full n) P q Range).
Local Notation SectionCarrier := (e @` setT).

Local Lemma analytic_section_image_linear_continuous i j (F : Hom (X i) (X j)) :
  continuous (F : T i -> T j).
Proof.
apply: (@norm_bounded_linear_continuous R (X i) (X j) (N i) (N j) (hN i) (hN j) F).
exists (@euclidean_operator_norm R i j F); split.
- exact: hom_operator_norm_nonnegative.
- exact: hom_operator_norm_bound.
Qed.

(** Source for [analytic_section_projection_local]: the
    linear spatial projection of Federer 4.3.18, p. 458,
    has the global Lipschitz bound supplied by 1.7.6, p. 33. *)
Lemma analytic_section_projection_local :
  @is_locally_metric_lipschitz R (T p) (T n) (Full p) q.
Proof.
have hQ : @is_metric_lipschitz_bound R (T p) (T n) (Full p) q (@euclidean_operator_norm R p n q).
  split; first exact: hom_operator_norm_nonnegative.
  move=> x y _ _; rewrite !real_norm_metric_distanceE.
  change (N n (hom_as_linear q x-hom_as_linear q y)<=@euclidean_operator_norm R p n q*N p (x-y)).
  by rewrite -linearB; exact: hom_operator_norm_bound.
exact: metric_lipschitz_is_local (metric_lipschitz_of_bound hQ).
Qed.
Local Notation hq := analytic_section_projection_local.
Local Notation Img m P hP hp := (@CurrentLipschitzPushforward.value R h2 p n m
  (Full p) (Full n) (hFull p) (hFull n) q Range hq P hP hp).
Local Notation CImg m P hP := (@CurrentFlatLipschitzPushforward.value R h2 p n m
  (Full p) (Full n) (hFull p) (hFull n) q Range hq P hP).

Local Lemma analytic_section_projection_inverse x : SectionCarrier x -> e (q x) = x.
Proof. by move=> [a _ <-]; rewrite hE. Qed.

(** Source for [analytic_section_projection_proper]: the
    projection in Federer 4.3.18, p. 459, is proper on the
    support lying in the section. Its compact target fibres
    lift into the compact image under e. *)
Lemma analytic_section_projection_proper m (P : C p m) :
  spt p m P `<=` SectionCarrier -> Proper m P.
Proof.
move=> hP.
apply: (@current_proper_support_compact_loci R h2 p n (Full p) (hFull p) (Full n) q Range m P).2=> K.
pose Y := smooth_compact_carrier K.
have hClosed : closed (q @^-1` Y : set (T p)).
  apply: (@continuous_closedP (T p) (T n) q).1; first exact: analytic_section_image_linear_continuous.
  exact: compact_closed (@metric_hausdorff R (T n)) (smooth_compact_is_compact K).
have hCY : @compact (T p) (e @` Y).
  apply: continuous_compact (smooth_compact_is_compact K).
  exact: continuous_subspaceT (@analytic_section_image_linear_continuous n p e).
apply: (@subclosed_compact (T p) (spt p m P `&` (q @^-1` Y)) (e @` Y)
  (closedI (@current_whole_support_closed R h2 p m (hFull p) P) hClosed) hCY).
move=> x [hx hY].
by exists (q x); last exact: analytic_section_projection_inverse (hP x hx).
Qed.

Local Lemma analytic_section_image_integral_flat m (P : C p m) (hP : Loc p m P)
    (hp : Proper m P) : Ana p m P -> spt p m P `<=` SectionCarrier -> LocalIF n m (Img m P hP hp).
Proof.
move=> hA hSup y _.
have [Q [hAQ [hIQ [hCQ [hQP hPQ]]]]] := @analytic_chain_compact_ball_germ R h2 p m P (e y) 1 hA ltr01.
have hQIF : IF p m Q := rectifiable_current_is_integral_flat (integral_current_is_rectifiable hIQ).
have [K hK] := hQIF.
pose hQ := @integral_flat_current_is_flat R h2 p m (Full p) (hFull p) Q hQIF.
pose hQL := @map_slice_flat_locally_flat R h2 p (Full p) (hFull p) m Q hQ.
pose hpQ := @analytic_section_projection_proper m Q (subset_trans hQP hSup).
exists (CImg m Q hQ); split.
  exists (@current_lipschitz_compact_image R p n (Full p) (Full n) (hFull p) q Range hq K).
  exact: (@nu_flat_push_integral_flat R h2 p n (Full p) (Full n) (hFull p) (hFull n)
    q Range hq K m Q hQ hK).
have hAvoid x : spt p m (P-Q) x -> ~ [set y] (q x).
  move=> hx hY.
  have [hX hOff] := hPQ x hx.
  have eX := analytic_section_projection_inverse (hSup x hX).
  apply: hOff.
  change (is_true (mdist (e y : T p) (x : T p) < 1)).
  by rewrite -eX (hY : q x=y) mdistxx.
have h := @current_tangent_image_germ R h2 p n m q hq P Q hP hQL hQ hp hpQ [set y] hAvoid.
by move=> hy; exact: h y hy erefl.
Qed.

Local Lemma analytic_section_image_support_depth m (P : C p m) (hP : Loc p m P)
    (hp : Proper m P) :
  spt p m P `<=` SectionCarrier ->
  (forall x, spt p m P x -> (@analytic_set_local_depth R p (spt p m P) x <= m)%N) ->
  forall y, spt n m (Img m P hP hp) y -> (@analytic_set_local_depth R n (spt n m (Img m P hP hp)) y <= m)%N.
Proof.
move=> hSup hDepth y hy.
have hSub : spt n m (Img m P hP hp) `<=` e @^-1` (spt p m P).
  move=> a /(@current_lipschitz_pushforward_support R h2 p n m
    (Full p) (Full n) (hFull p) (hFull n) q Range hq P hP hp) [x hx <-].
  by change (spt p m P (e (q x))); rewrite (analytic_section_projection_inverse (hSup x hx)).
have hY := hSub y hy.
apply: leq_trans _ (@analytic_linear_section_local_depth R n p e q hE (spt p m P) y m hY (hDepth _ hY)).
exact: (@analytic_chain_local_depth_local R n _ _ y 1 ltr01 (fun x hx _ => hSub x hx)).
Qed.

(** Source for [analytic_chain_linear_section_image]: the
    time-zero chain in Federer 4.3.18, p. 459, is analytic
    after projecting the actual proper image to the retracted
    coordinates. Both support dimensions use the same section. *)
Theorem analytic_chain_linear_section_image m (P : C p m) (hP : Loc p m P)
    (hp : Proper m P) : Ana p m P -> spt p m P `<=` SectionCarrier -> Ana n m (Img m P hP hp).
Proof.
move=> hAna hSup; split.
- exact: analytic_section_image_integral_flat hAna hSup.
- apply: analytic_section_image_support_depth hSup _.
  by case: hAna.
- case: m P hP hp hAna hSup=> [|j] P hP hp hAna hSup //=.
  have hB := @federer_4_2_28_boundary R h2 p (Full p) (hFull p) j P hAna.
  have hBS := subset_trans (@current_boundary_support_subset R h2 p j (Full p) (hFull p) P) hSup.
  pose hpB := @analytic_section_projection_proper j (bd p j P) hBS.
  rewrite (@current_lipschitz_pushforward_boundary R h2 p n j (Full p) (Full n) (hFull p) (hFull n)
    q Range hq P hP hp hpB).
  have [_ hDepth _] := hB.
  exact: (@analytic_section_image_support_depth j (bd p j P) _ hpB hBS hDepth).
Qed.
End AnalyticChainLinearSectionImage.
