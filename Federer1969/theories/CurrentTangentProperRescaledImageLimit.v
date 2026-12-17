(** Federer (1969), 4.3.16, pp. 456–457. The rescaled
    pushforwards converge to the pushforward by the differential.
    The source limit can be an arbitrary locally integral-flat cone. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormBoundedLinearTopology FiniteCoordinates EuclideanHomOperator HomSpaceTopology
  SmoothCompactSet SmoothCompactNeighbourhoods MetricClosedBalls EuclideanNormClosedBalls
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity ProperMapUP CurrentProperOnContainingSet
  CurrentSpaces CurrentLipschitzPushforwardSealed FlatCurrentsUP IntegralCurrentClassesUP
  LocalFlatCurrentProperImage CurrentTangentSequence CurrentTangentChartScaling
  CurrentTangentProperDifferential CurrentTangentRescaledLocalBounds
  CurrentTangentProperRescaledMaps CurrentTangentProperImageLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentProperRescaledImageLimit.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n p d : nat.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation T i := (real_norm_metric_space (hN i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) d).
Local Notation LocalIF i := (@is_locally_integral_flat_current R h2 i (Full i) (hFull i) d).
Local Notation LocalFlat i := (@is_locally_flat_current R h2 i d (Full i) (hFull i)).
Local Notation Lip f := (@is_locally_metric_lipschitz R (T n) (T p) (Full n) f).
Local Notation Range := (fun (_ : X n) (_ : True) => (Logic.I : True)).
Local Notation Id := (fun (_ : X n) (h : True) => h).
Local Notation DomainProper f := (is_proper_map
  (@current_map_on_containing_set R n p (Full n) (Full p) (Full n) Id f Range)).
Local Notation WholeProper f hF Q := (@local_flat_proper_on_support R h2 n p
  (Full n) (Full p) (hFull n) f Range hF d Q).
Local Notation Img f hf Q hQ hp := (@CurrentLipschitzPushforward.value R h2 n p d
  (Full n) (Full p) (hFull n) (hFull p) f Range hf Q hQ hp).
Local Notation Ball M := [set x : T n | N n x <= M].
Local Notation Bound A f L := (@is_metric_lipschitz_bound R (T n) (T p) A f L).

Variable (f : X n -> X p) (b : X n) (D : Hom (X n) (X p)).
Hypotheses (hf : Lip f) (hF : @is_proper_map (T n) (T p) f)
  (hDiff : has_norm_differential (N n) (N p) (Full n) f b D).
Variables alpha beta : R.
Hypotheses (hA : 0 < alpha) (hB : 0 < beta).
Hypothesis hLow : forall x, N p (f x-f b) <= beta -> alpha*N n (x-b) <= N p (f x-f b).
Local Notation rescaled r := (@current_tangent_chart_rescale R n p f b r).

(** Source for [current_tangent_differential_global_bound]: the
    differential in Federer 4.3.16, p. 457, has the global
    Lipschitz bound supplied by its operator norm (1.7.6, p. 34). *)
Lemma current_tangent_differential_global_bound :
  Bound (Full n) D (@euclidean_operator_norm R n p D).
Proof.
split; first exact: hom_operator_norm_nonnegative.
move=> x y _ _.
rewrite !real_norm_metric_distanceE.
change (N p (hom_as_linear D x-hom_as_linear D y) <= @euclidean_operator_norm R n p D * N n (x-y)).
by rewrite -linearB; exact: hom_operator_norm_bound.
Qed.

Local Notation hDLip := (metric_lipschitz_is_local (metric_lipschitz_of_bound
  current_tangent_differential_global_bound)).

(** Source for [current_tangent_differential_whole_proper]: the
    lower bound inherited by Df(b) gives its properness in
    Federer 4.3.16, pp. 456–457. *)
Lemma current_tangent_differential_whole_proper : @is_proper_map (T n) (T p) D.
Proof.
refine (@current_tangent_radially_bounded_map_proper R n p (fun x => D x) alpha
  (@metric_local_lipschitz_continuous_whole R (T n) (T p) D hDLip) hA _).
move=> x.
exact (@current_tangent_derivative_radial_bound R n p f b D alpha beta hDiff hB hLow x).
Qed.

Variable r : nat -> R.
Hypothesis hr : forall j, 0 < r j.
Hypothesis hEscape : @current_tangent_scales_escape R r.
Local Notation g j := (rescaled (r j)).
Local Notation hg j := (@current_tangent_rescaled_map_local R n p f hf b (r j) (hr j)).
Local Notation hPg j := (@current_whole_proper_domain R n p (g j)
  (@current_tangent_rescaled_map_proper R n p f b (r j) hF (hr j))).
Local Notation hPD := (@current_whole_proper_domain R n p D current_tangent_differential_whole_proper).

Local Lemma current_tangent_rescaled_preimages (W : set (T p)) :
  compact (closure W) ->
  exists (O : set (T n)) (K : smooth_compact_set (hN n) (Full n)) (i : nat),
    open O /\ closure O `<=` @interior (T n) (smooth_compact_carrier K) /\
    (forall x, W (D x) -> O x) /\ (forall j, (i<=j)%N -> forall x, W (g j x) -> O x).
Proof.
move=> hWC.
pose J := @Build_smooth_compact_set R (X p) (N p) (hN p) (Full p)
  (closure W) (fun _ _ => Logic.I) hWC.
have [s [hs hS]] := @current_tangent_norm_compact_bound R p J.
pose a := s+1.
have ha : 0 < a := ltr_wpDl hs ltr01.
pose k := a/alpha.
pose O := [set x : T n | mdist (0 : T n) x < k].
pose K0 := @Build_smooth_compact_set R (X n) (N n) (hN n) (Full n)
  (metric_closed_ball (0 : T n) k) (fun _ _ => Logic.I)
  (@euclidean_norm_closed_ball_compact R n 0 k).
have [K hK] := @smooth_compact_neighbourhood_exists R (X n) (N n) (hN n) n
  (@coordinate_basis R n) (@coordinate_basisP R n) (Full n) (hFull n) K0.
have hO : open O := metric_open_ball_open (0 : T n) k.
have hOK : closure O `<=` @interior (T n) (smooth_compact_carrier K).
  have hCl : @closed (T n) (metric_closed_ball (0 : T n) k) :=
    @metric_closed_ball_closed R (T n) 0 k.
  have hB0 : closure O `<=` smooth_compact_carrier K0.
    change (closure O `<=` metric_closed_ball (0 : T n) k).
    have h := @closureS (T n) O _ (fun x hx => ltW hx).
    by rewrite -((@closure_id (T n) _).1 hCl) in h.
  move=> x hx.
  exact: ((@norm_domain_interior_neighbourhood R (X n) (N n) (hN n) (smooth_compact_carrier K) x).1
    (hK x (hB0 x hx))).
have hy y : W y -> N p y < a.
  move=> hY; apply: le_lt_trans (hS y (subset_closure hY)) _.
  by rewrite /a -{1}[s]addr0 ltrD2l ltr01.
have hNear x : alpha*N n x < a -> O x.
  change (alpha*N n x < a -> is_true (mdist (0 : T n) x < k)).
  by rewrite real_norm_metric_distanceE sub0r inner_normN /k (ltr_pdivlMr _ _ hA) mulrC.
have [i hi] := @hEscape (a/beta) (divr_gt0 ha hB).
exists O,K,i; split=> //; split=> //; split.
- move=> x hX; apply: hNear.
  exact: le_lt_trans (@current_tangent_derivative_radial_bound R n p f b D alpha beta
    hDiff hB hLow x) (hy (D x) hX).
- move=> j hj x hX; apply: hNear.
  have hY := hy (g j x) hX.
  have hJ := hi j hj.
  rewrite (ler_pdivrMr _ _ hB) in hJ.
  have hBelow := le_trans (ltW hY) hJ.
  exact: le_lt_trans (@current_tangent_rescaled_radial_bound R n p f b alpha beta hLow
    (r j) (hr j) x hBelow) hY.
Qed.

(** Source for [current_tangent_proper_rescaled_image_limit]:
    the equality of limits in Federer 4.3.16, p. 457, before
    identifying the rescaled proper image with the image by g_r. *)
Theorem current_tangent_proper_rescaled_image_limit
    (S : nat -> C n) (Q : C n) (hS : forall j, LocalFlat n (S j))
    (hQ : LocalIF n Q) (hQL : LocalFlat n Q) :
  @is_current_local_flat_sequence_limit R h2 n d S Q ->
  @is_current_local_flat_sequence_limit R h2 p d
    (fun j => Img (g j) (hg j) (S j) (hS j) (WholeProper (g j) (hPg j) (S j)))
    (Img D hDLip Q hQL (WholeProper D hPD Q)).
Proof.
move=> hLimit.
apply: (@current_tangent_proper_image_limit R h2 n p d (fun j => g j) D
  (fun j => hg j) hDLip (fun j => hPg j) hPD S Q hS hQ hQL _ _ _ hLimit).
- by move=> W _ hWC; exact: current_tangent_rescaled_preimages hWC.
- move=> M hM.
  have [l [hl hRes]] := @current_tangent_rescaled_map_common_bound R n p f hf b.
  have [a [ha hResM]] := hRes M hM.
  have [i hi] := @hEscape a ha.
  pose L := Num.max l (@euclidean_operator_norm R n p D).
  have hlL : l <= L by rewrite /L le_max lexx.
  have hDL : @euclidean_operator_norm R n p D <= L by rewrite /L le_max lexx orbT.
  have hLL := le_trans hl hlL.
  exists L,i; split=> //; split.
  + split; first exact: le_trans ler01 hLL.
    move=> x y _ _.
    have hDX := current_tangent_differential_global_bound.2 x y Logic.I Logic.I.
    exact: (le_trans hDX (ler_wpM2r (@mdist_ge0 R (T n) x y) hDL)).
  + move=> j hj; have hLip := @hResM (r j) (hi j hj).
    split; first exact: le_trans ler01 hLL.
    move=> x y hx hy.
    exact: (le_trans (hLip.2 x y hx hy) (ler_wpM2r (@mdist_ge0 R (T n) x y) hlL)).
- move=> M e hM he.
  have [a [ha hNear]] := @current_tangent_chart_rescale_uniform R n p f b D M e hDiff hM he.
  have [i hi] := @hEscape a ha.
  exists i=> j hj x hx; exact: (@hNear (r j) (hi j hj) x hx).
Qed.
End CurrentTangentProperRescaledImageLimit.
