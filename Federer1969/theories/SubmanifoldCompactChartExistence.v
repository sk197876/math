(** Federer (1969), 4.1.31, pp.389–390:
    derive the precompact auxiliary chart from
    the original 3.1.19(4) coordinates, class-one
    local Lipschitz bounds and the earlier
    ball-valued extension theorem. No new
    global smoothness or range hypothesis is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import NormBoundedLinearTopology
  Hom RealNormUP NormMetric NormDifferentialUP NormOpenTopology
  NormClassOneUP NormRegularity NormOpenPreimage NormCoordinateSystemUP
  InnerNorm InnerMetric InnerNormedTopology InnerNormTopologyAdapters HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanAdditiveGroup EuclideanClosedBallGrowth
  EuclideanSubmanifoldUP SubmanifoldStraighteningCoordinates SubmanifoldChartsUP
  InnerClassOneLipschitzCover MetricClosedBalls MetricOpenShrinking LipschitzUP LipschitzBasic
  EuclideanBallLipschitzExtension KirszbraunExtensionUP KirszbraunExtension
  SubmanifoldCompactChartUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [euclidean_inner_closed_ball_compact]:
    the existing Euclidean compact-ball law
    in the literal general metric notation.
    See Federer 4.1.31, pp. 389–390. *)
Lemma euclidean_inner_closed_ball_compact (R : realType) n
    (a : inner_metric_space (@euclidean_inner_productP R n)) r :
  compact (metric_closed_ball a r).
Proof.
rewrite (@euclidean_metric_closed_ballE R n a r).
exact: (@euclidean_closed_ball_compact R n a r).
Qed.

(** Source for [submanifold_compact_coordinate_patch_exists]:
    every original manifold point has the
    precompact chart and the two original
    Lipschitz auxiliary extensions. Empty and
    zero-dimensional chart boundaries require no
    global dimension or compactness assumption.
    See Federer 4.1.31, pp. 389–390. *)
Theorem submanifold_compact_coordinate_patch_exists (R : realType) n m
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (hBU : B `<=` U) (hB : @is_euclidean_submanifold R n m 1%N B)
    b (hb : B b) :
  exists T0 V0 phi psi T Z c r Phi F,
    @is_submanifold_compact_coordinate_patch R n m U B b
      T0 V0 phi psi T Z c r Phi F.
Proof.
pose X := R_n R n; pose S := R_n R m.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose NS := inner_norm (@euclidean_inner_productP R m).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose hNS := inner_norm_real_norm (@euclidean_inner_productP R m).
pose IT := inner_metric_space (@euclidean_inner_productP R n).
pose ST := inner_metric_space (@euclidean_inner_productP R m).
have [T0 [V0 [phi [psi [hTb [hConv [hPhi [hPsi [hMap [hBack [hImage hCancel]]]]]]]]]]] :=
  @submanifold_convex_coordinates R n m 1%N B hB b hb.
have hCoordinate : is_norm_coordinate_system hNX hNS B T0 V0 phi psi 1%N.
  by constructor.
have hbT0 := @norm_domain_interior_member R X NX hNX T0 b hTb.
have hPhiOne := (@norm_class_firstP R X S NX NS hNX hNS T0 phi).1 hPhi.
have hPsiOne := (@norm_class_firstP R S X NS NX hNS hNX V0 psi).1 hPsi.
have [L [hL [hbL [hLT hLipPhi]]]] :=
  @inner_class_one_local_lipschitz_patch R X S
    (@euclidean_inner_product R n) (@euclidean_inner_product R m)
    (@euclidean_inner_productP R n) (@euclidean_inner_productP R m)
    T0 phi b hbT0 hPhiOne.
have hUOwn : @open (real_norm_metric_space hNX) U.
  rewrite openE=> x hx; exact: (@norm_domain_interior_neighbourhood R X NX hNX U x).1 (@hU x hx).
have hUInner := (@inner_norm_openP R X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) U).2 hUOwn.
have [a [ha hBall]] := @metric_open_contains_closed_ball R IT (L `&` U) b
  (openI hL hUInner) (conj hbL (@hBU b hb)).
pose O : set IT := [set x : IT | @mdist R IT b x<a].
have hO : @open IT O := @metric_open_ball_open R IT b a.
have hbO : O b.
  change (is_true (@mdist R IT b b<a)); by rewrite mdistxx.
have hOLU : O `<=` L `&` U.
  move=> x hx; exact: (@hBall x (ltW hx)).
pose c := phi b.
have hcV0 : V0 c := @hMap b hbT0.
have hBase : psi c=b := @norm_coordinate_base_inverse R X S NX NS hNX hNS
  B T0 V0 phi psi 1%N hCoordinate b hb hbT0.
have [J [hJ [hcJ [hJV hLipPsi]]]] :=
  @inner_class_one_local_lipschitz_patch R S X
    (@euclidean_inner_product R m) (@euclidean_inner_product R n)
    (@euclidean_inner_productP R m) (@euclidean_inner_productP R n)
    V0 psi c hcV0 hPsiOne.
have hOOwn := (@inner_norm_openP R X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) O).1 hO.
have hPreOwn := @norm_class_zero_open_preimage R S X NS NX hNS hNX V0 O psi
  (norm_class_continuous hPsi) hOOwn.
have hPre := (@inner_norm_openP R S (@euclidean_inner_product R m)
  (@euclidean_inner_productP R m) [set u | V0 u /\ O (psi u)]).2 hPreOwn.
have hcPre : V0 c /\ O (psi c) by split; last by rewrite hBase.
have [d [hd hSourceBall]] := @metric_open_contains_closed_ball R ST
  ([set u | V0 u /\ O (psi u)] `&` J) c (openI hPre hJ) (conj hcPre hcJ).
pose r := d/2.
have hr : 0<r by rewrite /r divr_gt0 // ltr0n.
have hrd : r<d by rewrite /r; lra.
pose Z : set ST := [set u : ST | @mdist R ST c u<d].
pose V : set ST := [set u : ST | @mdist R ST c u<r].
pose A : set ST := @metric_closed_ball R ST c r.
pose T : set IT := O `&` [set x | T0 x /\ V (phi x)].
have hZ : @open ST Z := @metric_open_ball_open R ST c d.
have hV : @open ST V := @metric_open_ball_open R ST c r.
have hZT : forall u,Z u -> V0 u /\ O (psi u) /\ J u.
  move=> u hu; have [[h0 hOpsi] hJu] := @hSourceBall u (ltW hu).
  by split; last split.
have hAZ : A `<=` Z.
  move=> u hu; exact: (le_lt_trans hu hrd).
have hVA : V `<=` A by move=> u hu; exact: ltW hu.
have hVZ : V `<=` Z by move=> u hu; exact: hAZ u (hVA u hu).
have hVOwn := (@inner_norm_openP R S (@euclidean_inner_product R m)
  (@euclidean_inner_productP R m) V).1 hV.
have hTPreOwn := @norm_class_zero_open_preimage R X S NX NS hNX hNS T0 V phi
  (norm_class_continuous hPhi) hVOwn.
have hTPre := (@inner_norm_openP R X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) [set x | T0 x /\ V (phi x)]).2 hTPreOwn.
have hT : open T := openI hO hTPre.
have hbT : T b.
  split; first exact: hbO.
  split; first exact: hbT0.
  change (is_true (@mdist R ST c c<r)); by rewrite mdistxx.
have hTCompact : @compact IT (@closure IT T).
  apply: (@subclosed_compact IT (@closure IT T) (@metric_closed_ball R IT b a)).
  - exact: closed_closure.
  - exact: euclidean_inner_closed_ball_compact.
  - move=> x hx.
    apply: (@metric_open_ball_closure_bound R IT b a x).
    exact: (@closureS IT T O (fun x hx=>hx.1) x hx).
have hTU : @closure IT T `<=` U.
  move=> x hx.
  have hClosedBall : @metric_closed_ball R IT b a x.
    apply: (@metric_open_ball_closure_bound R IT b a x).
    exact: (@closureS IT T O (fun x hx=>hx.1) x hx).
  exact: (@hBall x hClosedBall).2.
have hPsiZ : @is_metric_lipschitz R ST IT Z psi.
  have [M [hM hBound]] := hLipPsi.
  exists M; split; first exact: hM.
  exact: (@metric_lipschitz_bound_restrict R ST IT J Z psi M
    (fun u hu=>(hZT u hu).2.2) hBound).
have hPsiImage : forall u,Z u -> U (psi u).
  move=> u hu; exact: (hOLU _ (hZT u hu).2.1).2.
have hPatchImage : psi @` V=B `&` T.
  apply: funext=> x; apply: propext; split.
  - move=> [u hu <-].
    have hOld := @norm_coordinate_backward_membership R X S NX NS hNX hNS
      B T0 V0 phi psi 1%N hCoordinate u (hZT u (hVZ u hu)).1.
    split; first exact: hOld.1.
    split; first exact: (hZT u (hVZ u hu)).2.1.
    split; first exact: hOld.2.
    by rewrite (@hCancel u (hZT u (hVZ u hu)).1).
  - move=> [hBx [hOx [hT0x hVx]]].
    exists (phi x); first exact: hVx.
    exact: (@norm_coordinate_base_inverse R X S NX NS hNX hNS B T0 V0
      phi psi 1%N hCoordinate x hBx hT0x).
have hPhiT : @is_metric_lipschitz R IT ST T phi.
  have [M [hM hBound]] := hLipPhi.
  exists M; split; first exact: hM.
  exact: (@metric_lipschitz_bound_restrict R IT ST L T phi M
    (fun x hx=>(hOLU x hx.1).1) hBound).
have [M [hM hMBound]] := hPhiT.
have [Phi [hPhiAgree [hPhiGlobal hPhiRange]]] :=
  @euclidean_ball_lipschitz_extension_exists R n m T phi M c r (ltW hr) hMBound
    (fun x hx=>hVA (phi x) hx.2.2).
have hPhiLip : @is_metric_lipschitz R IT ST setT Phi by exists M; split.
have [N [hN hNBound]] := hPsiZ.
have hACBound : @is_metric_lipschitz_bound R ST IT A psi N :=
  @metric_lipschitz_bound_restrict R ST IT Z A psi N hAZ hNBound.
pose F := @euclidean_lipschitz_extension R m n A psi N hACBound.
have hF := @euclidean_lipschitz_extension_specification R m n A psi N hACBound.
have hFLip : @is_metric_lipschitz R ST IT setT F.
  exists N; split; first exact: hN; exact: kirszbraun_extension_bound_law hF.
have hFAgree : forall u,A u -> F u=psi u.
  exact: kirszbraun_extension_agreement_law hF.
exists T0,V0,phi,psi,T,Z,c,r,Phi,F; constructor.
- exact: hr.
- exact: hCoordinate.
- exact: hT.
- exact: hbT.
- move=> x hx; exact: hx.2.1.
- exact: hTCompact.
- exact: hTU.
- exact: hZ.
- exact: hAZ.
- move=> u hu; exact: (hZT u hu).1.
- exact: hPsiZ.
- exact: hPsiImage.
- exact: hPatchImage.
- move=> x hx; exact: hx.2.2.
- exact: hPhiLip.
- move=> x; exact: hAZ _ (hPhiRange x).
- exact: hPhiAgree.
- exact: hFLip.
- exact: hFAgree.
- move=> u hu; rewrite hFAgree; first exact: hPsiImage (hAZ u hu); exact: hu.
Qed.
