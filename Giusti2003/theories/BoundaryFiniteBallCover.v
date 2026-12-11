(** Giusti (2003), Theorem 10.3, p. 353.
    Centre the same spherical chart at each point of the boundary
    by an orthogonal change of coordinates and take a finite cover. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateSplit
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerNormInequalities
  Bilinear EllipticSymbolOperator RealNormUP NormMetric EuclideanClosedBallCompact MetricClosedSeparation LipschitzFunctionCompact CompactFiniteCover MetricClosedBalls
  OrthogonalMaps UnitVectorOrthogonalMap SphereIntegralParametric.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryHalfBall BallBoundaryChartLipschitz.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFiniteBallCover.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation dot := (@euclidean_inner_product R n.+1).
Local Notation tail := (@coordinate_tail R n).
Local Notation head := (@coordinate_head R n).
Local Notation join := (@euclidean_join R n).
Local Notation e := (@coordinate_basis R n.+1 ord0).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation sphere := [set p : E | NX p = r].
Local Notation pole := (join (0,r)).

Local Lemma giusti_8_5_ball_chart_pole : pole = r*:e.
Proof.
rewrite /euclidean_join /= linear0 add0r.
apply/ffunP=> i.
rewrite /coordinate_head_inclusion /coordinate_basis !ffunE scalar_scaleE.
by case: (i == ord0); rewrite ?mulr1 ?mulr0.
Qed.

Local Lemma giusti_8_5_ball_chart_pole_image : chart pole = 0.
Proof.
rewrite giusti_8_5_ball_boundary_chart_join /giusti_8_5_spherical_graph normr0 expr0n // subr0.
rewrite sqrtr_sqr (ger0_norm (ltW hr)) subrr /euclidean_join /= !linear0 addr0.
exact: erefl.
Qed.

Theorem giusti_10_3_ball_chart_at_boundary_point p : sphere p ->
  exists Q : {linear X -> X}, is_orthogonal_map dot dot Q /\ Q p = pole /\
    forall x, NX (x-p) < r/12 -> small (Q x) /\ NX (chart (Q x)) < r/4.
Proof.
move=> hp.
have hu : NX (r^-1*:p) = 1.
  have hn : 0 <= r^-1 by rewrite invr_ge0; exact: ltW hr.
  have hp0 : NX p = r := hp.
  by rewrite inner_normZ (ger0_norm hn) hp0 mulVf ?gt_eqF.
have [Q [hQ hQe]] := @unit_vector_orthogonal_map_exists R n.+1 (r^-1*:p) e (ltn0Sn n) hu
  (@coordinate_basis_inner_norm R n.+1 ord0).
exists Q; split=> //.
have hEq : Q p = pole.
  have he : p = r*:(r^-1*:p) by rewrite scalerA mulfV ?gt_eqF // scale1r.
  by rewrite {1}he linearZ hQe giusti_8_5_ball_chart_pole.
split=> // x hx.
have h12 : 0 < (12:R) by rewrite ltr0n.
have h4 : 0 < (4:R) by rewrite ltr0n.
have e12 : (12:R)^-1*12 = 1 by rewrite mulVf ?pnatr_eq0.
have e2 : (2:R)^-1*2 = 1 by rewrite mulVf ?pnatr_eq0.
have h12r : r/12 < r/2.
  rewrite ltr_pM2l //.
  lra.
have hOrth := @orthogonal_map_norm R X X dot dot hX hX Q hQ.
have hDist : NX (Q x-pole) < r/12.
  by rewrite -hEq -linearB hOrth.
pose w := Q x-pole.
have hW : `|(join (tail w,head w) : E)| < r/2.
  rewrite (@euclidean_splitK R n w) inner_norm_topologyE.
  exact: lt_trans hDist h12r.
have hTail := (@giusti_8_5_flat_half_ball_coordinates R n r (tail w) (head w) hW).1.
have hpT : tail pole = (0 : Z) := congr1 fst (@euclidean_joinK R n (0,r)).
have ht : tail (Q x) = tail w by rewrite /w (linB (@coordinate_tail_linear R n)) hpT subr0.
have hs : small (Q x) by rewrite /small /giusti_8_5_ball_chart_smaller_strip /= ht.
have hps : small pole by rewrite /small /giusti_8_5_ball_chart_smaller_strip /= hpT normr0 divr_gt0 ?ltr0n.
split=> //.
have hLip := (@giusti_8_5_ball_chart_lipschitz R n r hr).2 (Q x) pole hs hps.
rewrite !inner_metric_distanceE giusti_8_5_ball_chart_pole_image subr0 in hLip.
apply: le_lt_trans hLip _.
have e4 : (4:R)^-1*4 = 1 by rewrite mulVf ?pnatr_eq0.
have eInv : 3*(12:R)^-1 = 4^-1 by lra.
have eR : 3*(r/12) = r/4 by rewrite mulrCA eInv.
rewrite -eR.
by rewrite ltr_pM2l ?ltr0n.
Qed.

Theorem giusti_10_3_ball_boundary_finite_cover (d : R) : 0 < d ->
  exists F : {fset E}, (forall p, p \in F -> sphere p) /\
    forall x, sphere x -> exists p, p \in F /\ NX (x-p) < d.
Proof.
move=> hd.
have hBounded : metric_boundedly_compact E.
  by move=> a b _; exact: (@euclidean_closed_metric_ball_compact R n.+1 a b).
have hCmp := @metric_distance_sphere_compact R E 0 r hBounded (ltW hr).
have eS : [set x : E | mdist (0 : E) x = r] = sphere.
  apply/seteqP; split=> x; by rewrite /= metric_sym inner_metric_distanceE subr0.
rewrite eS in hCmp.
pose B p := [set x : E | mdist p x < d].
have hCover : sphere `<=` \bigcup_(p in sphere) B p.
  move=> x hx; exists x=> //.
  by rewrite /B /= mdistxx.
have [F hF hFc] := @compact_open_finite_cover E E sphere B sphere hCmp
  (fun p _ => metric_open_ball_open p (d)) hCover.
exists F; split.
- by move=> p hp; exact: (set_mem (hF p hp)).
move=> x hx.
have [p hp hpx] := hFc x hx.
exists p; split=> //.
by move: hpx; rewrite /B /= metric_sym inner_metric_distanceE.
Qed.
Theorem giusti_10_3_ball_finite_interior_and_boundary_cover (delta : R) :
  0 < delta -> 2*delta < r/12 -> delta < r ->
  exists F : {fset E}, (forall p, p \in F -> sphere p) /\
    forall x, NX x < r -> NX x <= r-delta \/
      exists p, p \in F /\ NX (x-p) < r/12.
Proof.
move=> hd hSmall hdr.
have [F [hF hCover]] := @giusti_10_3_ball_boundary_finite_cover delta hd.
exists F; split=> // x hx.
case: (leP (NX x) (r-delta))=> hInner; first by left.
right.
have hx0 : 0 < NX x := lt_trans (ltac:(by rewrite subr_gt0) : 0 < r-delta) hInner.
pose c := r/(NX x).
pose y : E := c*:x.
have hC : 1 <= c by rewrite /c ler_pdivlMr // mul1r; exact: ltW hx.
have hCT : c*NX x = r by rewrite /c divfK // gt_eqF.
have hy : sphere y by change (NX y = r); rewrite /y inner_normZ (ger0_norm (le_trans ler01 hC)) hCT.
have hDist : NX (x-y) < delta.
  have he : x-y = (1-c)*:x by rewrite /y scalerBl scale1r.
  have hC0 : 0 <= c-1 by rewrite subr_ge0.
  rewrite he inner_normZ -opprB normrN (ger0_norm hC0) mulrBl mul1r hCT.
  lra.
have [p [hp hCap]] := hCover y hy.
exists p; split=> //.
have e : (x-y)+(y-p) = x-p by rewrite -addrA [(-y)+(y-p)]addrA addNr add0r.
have hTri := @inner_norm_triangle R X dot hX (x-y) (y-p).
rewrite e in hTri.
apply: le_lt_trans hTri _.
apply: lt_le_trans (ltrD hDist hCap) _.
have h2 : (2:R)*delta = delta+delta by ring.
by rewrite -h2; exact: ltW hSmall.
Qed.
End BoundaryFiniteBallCover.
