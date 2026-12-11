(** Federer (1969), 4.3.16–17, pp. 455–458. The local flat
    rescaling of an ordinary current germ is unchanged on each
    fixed compact target neighbourhood for sufficiently large
    dilation. This is the affine-interior case of 4.3.17(1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology constructive_ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness MetricOpenShrinking MetricClosedBalls InnerMetric
  TopDifferentialJetFamily EuclideanDistributionMeasureContext
  CurrentSpaces CurrentMassSealed CurrentMassFiniteAlgebra
  CurrentWholeSupportClosed IntegralCurrentUnionGroups TopologicalGroupUP
  CurrentTangentLocalFlat CurrentTangentRescaling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentGermLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation Rescale b r hr T :=
  (@current_tangent_rescale R h2 n m b r hr T).

(** Source for [current_tangent_rescale_eventually_avoids]: the support
    of the scaled current remains disjoint from any fixed test region
    if its original support misses the centre, as in 4.3.16, p. 456. *)
Lemma current_tangent_rescale_eventually_avoids (T : C) (b : X) (W : set XT) :
  ~ spt T b -> compact (closure W) ->
  exists L : R, 0 < L /\
    forall r (hr : 0 < r), L <= r -> spt (Rescale b r hr T) `<=` ~` W.
Proof.
move=> hOff hW.
have hOpen := closed_openC (@current_whole_support_closed R h2 n m hFull T).
have [q [hq hBall]] := @metric_open_contains_closed_ball R XT
  (~` spt T) b hOpen hOff.
have hWI : @compact IT (closure W).
  have hC := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_norm_to_inner R n)) hW.
  by rewrite image_id in hC.
have [c hc] := @compact_norm_bounded R n (closure W) hWI.
pose a := Num.max 1 c.
have ha : 0 < a.
  apply: lt_le_trans ltr01 _.
  by rewrite /a le_max lexx.
have hA : c <= a by rewrite /a le_max lexx ?orbT.
pose L := a / q.
have hL : 0 < L := divr_gt0 ha hq.
exists L; split; first exact hL.
move=> r hr hR y hy hyW.
have [x hX eY] := @current_tangent_rescale_support R h2 n m b r hr T y hy.
apply: (hBall x _ hX).
change (mdist (b : XT) (x : XT) <= q).
rewrite real_norm_metric_distanceE
  (@real_seminorm_subtract R X NX hNX.1 b x).
rewrite -(ler_pM2l hr).
have hrq : a <= r * q.
  by move: hR; rewrite /L (ler_pdivrMr _ _ hq) mulrC.
apply: le_trans _ hrq.
have hY := le_trans (hc y (@subset_closure XT W y hyW)) hA.
by move: hY; rewrite -eY inner_normZ (ger0_norm (ltW hr)).
Qed.

(** Source for [current_tangent_rescale_germ_limit]: the first,
    affine-interior step in Federer 4.3.17(1), pp. 457–458.
    On an ordinary germ of the affine model, its invariant
    centred plane is the literal local flat limit. *)
Lemma current_tangent_rescale_germ_limit (T S P : C) (b : X) :
  ~ spt (T - S) b -> (forall r (hr : 0 < r), Rescale b r hr S = P) ->
  @is_current_local_flat_limit_at_infinity R h2 n m
    (fun r hr => Rescale b r hr T) P.
Proof.
move=> hNear hP W hOpen hW delta hDelta.
have [L [hL hAvoid]] := current_tangent_rescale_eventually_avoids hNear hW.
exists L; split; first exact hL.
move=> r hr hR.
apply: (@current_local_flat_near_rectifiable R h2 n m W delta
  (Rescale b r hr T - P) 0).
- exact: (subgroup_unit (@rectifiable_current_union_subgroup R h2 n
    m Full hFull)).
- by rewrite (@current_mass_zero R h2 n m Full hFull) lte_fin.
rewrite subr0 -(hP r hr) -current_tangent_rescale_sub.
exact: (@hAvoid r hr hR).
Qed.
End CurrentTangentGermLimit.
