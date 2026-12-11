(** Federer (1969), 4.1.31(2), pp. 389–390, and 4.2.26, pp. 425,
    432. Pushing an integral flat germ to the full Euclidean
    space preserves its modular support at interior points. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import IntegralCurrentUnionInclusions
  GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  MetricOpenShrinking MetricClosedBalls HilbertFormCompactness
  NormBoundedLinearTopology CurrentSpaces FlatCurrentsUP
  IntegralCurrentClassesUP IntegralCurrentInclusions
  FlatChainLocalisationTransfer FlatChainsModNuCongruence
  FlatChainsModNuRepresentative CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic EuclideanRadialBallRetraction
  NuRadialRetractionLocality NuSubmanifoldModularSupportLocal
  NuSubmanifoldOpenPush.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldOpenInclusion.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C V hV := (@current_space R h2 n V hV m).
Local Notation GIF V hV := (@is_integral_flat_current R h2 n V hV m).
Local Notation spt V hV := (@current_support R h2 n V hV m).
Local Notation sptNu V hV := (@nu_support R h2 n V hV nu m).
Local Notation Flat := (@is_flat_current R h2 n m U hU).
Local Notation Id := (fun (x : X) => x).
Local Notation hId := (fun (x : X) (_ : U x) => (Logic.I : True)).
Local Notation lId := (@flat_chain_localisation_identity_lipschitz R n U hU).
Local Notation Inc := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  U F hU hF Id hId lId).

(** Source for [nu_submanifold_open_inclusion_modular_support]:
    The compact flat inclusion of 4.1.14, p. 371, does not change
    p. 425 modular support inside the original open domain. Pull
    back an ambient representative with a retraction of a ball
    around the point, using the local restriction on pp. 389–390. *)
Theorem nu_submanifold_open_inclusion_modular_support (T : C U hU)
    (hTF : Flat T) (a : X) :
  GIF U hU T -> U a ->
  (sptNu F hF (Inc T hTF) a <-> sptNu U hU T a).
Proof.
move=> hTI ha.
have hPT := @nu_submanifold_open_push_integral_flat R h2 n n
  U F hU hF Id hId lId m T hTF hTI.
split.
- move=> hAt; apply: contrapT=> hNo.
  have [S [hSI [hST hOff]]] :=
    (@nu_submanifold_modular_support_avoid R h2 n nu m U hU T a).1 hNo.
  have hSF := integral_flat_current_is_flat hSI.
  have hPS := @nu_submanifold_open_push_integral_flat R h2 n n
    U F hU hF Id hId lId m S hSF hSI.
  have hSC := @nu_submanifold_open_push_congruent R h2 n n nu
    U F hU hF Id hId lId m S T hSF hTF hSI hTI hST.
  apply: ((@nu_submanifold_modular_support_avoid R h2 n nu m F hF
    (Inc T hTF) a).2 _ hAt).
  exists (Inc S hSF); split; first exact hPS.
  split; first exact hSC.
  move=> hy; apply: hOff.
  exact: (@flat_chain_localisation_push_support R h2 n U F hU hF hId
    m S hSF a hy).
move=> hAt; apply: contrapT=> hNo.
have [S [hSI [hST hOff]]] :=
  (@nu_submanifold_modular_support_avoid R h2 n nu m F hF (Inc T hTF) a).1 hNo.
have hOpen : @open XT U.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX U x).1 (@hU x hx).
have [r [hr hBall]] := @metric_open_contains_closed_ball R XT U a hOpen ha.
have hBallU x : NX (x - a) <= r -> U x.
  move=> hx; apply: hBall.
  by rewrite /metric_closed_ball /= real_norm_metric_distanceE
    (@real_seminorm_subtract R X NX hNX.1 a x).
have [q hQ] := @euclidean_radial_ball_retraction_exists R n a r (ltW hr).
pose hImg := @nu_radial_retract_into_open R n U a r hBallU q hQ.
pose hLocal := @nu_radial_retract_local_lipschitz R n a r q hQ.
pose qPush := @CurrentFlatLipschitzPushforward.value R h2 n n m
  F U hF hU q hImg hLocal.
pose hIF := (@CurrentFlatLipschitzPushforward.laws R h2 n n m
  U F hU hF Id hId lId T hTF).1.
have hSF := integral_flat_current_is_flat hSI.
pose Q := qPush (Inc T hTF) hIF.
pose Y := qPush S hSF.
have hQI := @nu_submanifold_open_push_integral_flat R h2 n n
  F U hF hU q hImg hLocal m (Inc T hTF) hIF hPT.
have hYI := @nu_submanifold_open_push_integral_flat R h2 n n
  F U hF hU q hImg hLocal m S hSF hSI.
have hYQ := @nu_submanifold_open_push_congruent R h2 n n nu
  F U hF hU q hImg hLocal m S (Inc T hTF) hSF hIF hSI hPT hST.
have hYOff : ~ spt U hU Y a.
  move=> hy.
  have [x hx ex] := @current_flat_lipschitz_pushforward_support R h2 n n m
    F U hF hU q hImg hLocal S hSF a hy.
  have hQB : NX (q x - a) < r by rewrite ex subrr inner_norm0.
  have hxB := @nu_radial_retract_open_ball_preimage R n a r hr q hQ x hQB.
  have e : x = a by rewrite -[x](@nu_radial_retract_fixed_open_ball
    R n a r q hQ x hxB) ex.
  by apply: hOff; rewrite -e.
have hQOff := (@nu_submanifold_modular_support_avoid R h2 n nu m U hU Q a).2
  (ex_intro _ Y (conj hYI (conj hYQ hYOff))).
have hNear := @nu_radial_retract_inclusion_agrees_near R h2 n m U hU
  a r hr hBallU q hQ T hTF.
have hQAt : sptNu U hU Q a :=
  (@nu_submanifold_modular_support_local R h2 n nu m U hU T Q a
    hTI hQI hNear).1 hAt.
exact (hQOff hQAt).
Qed.
End NuSubmanifoldOpenInclusion.
