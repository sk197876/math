(** Federer (1969), 4.1.31(2), pp.389–390:
    shrink the original precompact coordinate chart
    inside any prescribed ambient neighbourhood.
    Its retained manifold section is the image
    of an actual connected parameter ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormClassZeroTopology NormRegularity NormOpenPreimage NormCoordinateSystemUP
  InnerNorm InnerMetric InnerNormTopologyAdapters HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormLinearDomainLaws
  NormConvexConnected MetricClosedBalls MetricOpenShrinking SubmanifoldCompactChartUP
  InnerConvex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section ConnectedCoordinatePatch.
Variable R : realType.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation S := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NS := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNS := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ST := (real_norm_metric_space hNS).
Local Notation SI := (inner_metric_space (@euclidean_inner_productP R m)).
Variables U B : set X.
Variable b : X.
Variables T0 : set X.
Variables V0 : set S.
Variables (phi : X->S) (psi : S->X).
Variables (T : set X) (Z : set S) (c : S) (r : R).
Variables (Phi : X->S) (F : S->X).
Hypothesis hPatch : @is_submanifold_compact_coordinate_patch R n m U B b
  T0 V0 phi psi T Z c r Phi F.
Hypothesis hb : B b.
Local Notation V := ([set u : SI | mdist (c : SI) u<r]).

(** Source for [submanifold_connected_coordinate_patch_exists]:
    connected and relatively open Q is
    an exact ambient section B intersect O.
    Every retained parameter and manifold point
    remains in the original chart domains.
    See Federer 4.1.31(2), pp. 389–390. *)
Theorem submanifold_connected_coordinate_patch_exists (W : set X)
    (hW : @open XT W) (hWb : W b) (hWT : W `<=` T) :
  exists D : set S, exists O : set X,
    @open ST D /\ @connected ST D /\ D (phi b) /\ D `<=` V /\
    @open XT O /\ O b /\ O `<=` W /\
    psi @` D=B `&` O /\
    @open (subspace (B : set XT)) (B `&` O) /\
    @connected XT (B `&` O).
Proof.
pose hCoordinate := compact_coordinate_original_chart hPatch.
have hbT := compact_coordinate_base hPatch.
have hbT0 := compact_coordinate_target_subset hPatch hbT.
have hBase : psi (phi b)=b := norm_coordinate_base_inverse hCoordinate hb hbT0.
have hVV0 : V `<=` V0.
  move=> u hu.
  have hClosed : @metric_closed_ball R SI c r u := ltW hu.
  have hInside : Z u := compact_coordinate_source_compact_inside hPatch hClosed.
  exact (compact_coordinate_source_subset hPatch hInside).
have hV : @open ST V := (@inner_norm_openP R S
  (@euclidean_inner_product R m) (@euclidean_inner_productP R m) V).1
  (@metric_open_ball_open R SI c r).
have hPre := @norm_class_zero_open_preimage R S X NS NX hNS hNX V0 W psi
  (norm_class_continuous (norm_coordinate_class_backward hCoordinate)) hW.
have hPoint : (V `&` [set u | V0 u /\ W (psi u)]) (phi b).
  split; first exact (compact_coordinate_forward_image hPatch hbT).
  split; first exact (norm_coordinate_forward_range hCoordinate hbT0).
  by rewrite hBase.
have [d [hd hBall]] := @metric_open_contains_closed_ball R ST
  (V `&` [set u | V0 u /\ W (psi u)]) (phi b) (openI hV hPre) hPoint.
pose D : set S := [set u : ST | mdist (phi b : ST) u<d].
have hD : @open ST D := @metric_open_ball_open R ST (phi b) d.
have hDb : D (phi b).
  change (is_true (@mdist R ST (phi b) (phi b) < d)).
  by rewrite mdistxx.
have hDV : D `<=` V by move=> u hu; exact: (@hBall u (ltW hu)).1.
have hDBack : forall u,D u->W (psi u).
  move=> u hu; exact: (@hBall u (ltW hu)).2.2.
have hDConvex : is_inner_convex D.
  have hFormula : D=[set u | NS (u-phi b)<d].
    apply: funext=> u; apply: propext.
    change (is_true (NS (phi b-u)<d) <-> is_true (NS (u-phi b)<d)).
    by rewrite (real_seminorm_subtract hNS.1 (phi b) u).
  rewrite hFormula; exact: (@norm_open_ball_convex R S NS hNS (phi b) d).
have hDConnected := @norm_inner_convex_connected R S NS hNS D hDConvex.
have hPhiPre := @norm_class_zero_open_preimage R X S NX NS hNX hNS T0 D phi
  (norm_class_continuous (norm_coordinate_class_forward hCoordinate)) hD.
pose O := W `&` [set x | T0 x /\ D (phi x)].
have hO : @open XT O := openI hW hPhiPre.
have hOb : O b by split; last split.
have hOW : O `<=` W by move=> x hx; exact: hx.1.
have hImage : psi @` D=B `&` O.
  apply: funext=> x; apply: propext; split.
  - move=> [u hu <-].
    have huV0 := @hVV0 u (@hDV u hu).
    have hMembership := norm_coordinate_backward_membership hCoordinate huV0.
    split; first exact: hMembership.1.
    split; first exact: @hDBack u hu.
    split; first exact: hMembership.2.
    by rewrite (norm_coordinate_cancel hCoordinate huV0).
  - move=> [hxB [hxW [hxT0 hxD]]].
    exists (phi x); first exact: hxD.
    exact (@norm_coordinate_base_inverse R X S NX NS hNX hNS B T0 V0 phi psi 1%N hCoordinate x hxB hxT0).
have hContinuous : {within (D : set ST),continuous (psi : ST->XT)}.
  apply: continuous_in_subspaceT=> u /asboolP hu.
  exact: (@norm_class_zero_continuous_at R S X NS NX hNS hNX V0 psi u
    (norm_class_continuous (norm_coordinate_class_backward hCoordinate))
    (@hVV0 u (@hDV u hu))).
have hConnectedImage := connected_continuous_connected hDConnected hContinuous.
exists D,O; split; first exact: hD.
split; first exact: hDConnected.
split; first exact: hDb.
split; first exact: hDV.
split; first exact: hO.
split; first exact: hOb.
split; first exact: hOW.
split; first exact: hImage.
split.
- apply: openI; [exact: open_subspaceT|exact: open_subspaceW hO].
- by rewrite -hImage.
Qed.
End ConnectedCoordinatePatch.
