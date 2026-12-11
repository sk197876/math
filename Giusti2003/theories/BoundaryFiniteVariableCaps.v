(** Giusti (2003), Theorem 10.3, p. 353. A finite family of
    neighbourhoods of boundary points, with their individual
    radii, covers a collar of the ball. The remaining part lies
    in a smaller concentric ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormedTopology InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric EuclideanClosedBallCompact
  MetricClosedBalls MetricClosedSeparation LipschitzFunctionCompact CompactFiniteCover CompactNormDomainRadius.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFiniteVariableCaps.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation sphere := [set x : E | NX x=r].
Variable radius : E -> R.
Hypothesis hR : forall x, sphere x -> 0 < radius x.
Local Notation cap y := [set x : E | mdist y x < radius y].

Theorem giusti_10_3_finite_variable_caps :
  exists F : {fset E}, (forall p, p \in F -> sphere p) /\
    exists r0, 0 < r0 /\ r0 < r /\
      forall x, NX x < r -> NX x < r0 \/ exists p, p \in F /\ NX (x-p) < radius p.
Proof.
have hBounded : metric_boundedly_compact E.
  by move=> v d _; exact: (@euclidean_closed_metric_ball_compact R m v d).
have hSC := @metric_distance_sphere_compact R E 0 r hBounded (ltW hr).
have eS : [set x : E | mdist (0 : E) x = r] = sphere.
  by apply/seteqP; split=> x; rewrite /= metric_sym inner_metric_distanceE subr0.
rewrite eS in hSC.
have hC : sphere `<=` \bigcup_(p in sphere) cap p.
  move=> x hx; exists x=> //; rewrite /= mdistxx; exact: hR hx.
have [F hF hSF] := @compact_open_finite_cover E E sphere (fun p => cap p) sphere hSC
  (fun p _ => metric_open_ball_open p (radius p)) hC.
pose A := \bigcup_(p in [set p | p \in F]) cap p.
have hDomain x (hx : sphere x) : exists e : R, 0 < e /\ forall y, mdist x y < e -> A y.
  have [p hp hpx] := hSF x hx.
  pose e := radius p-mdist p x.
  have he : 0 < e by rewrite /e subr_gt0.
  exists e; split=> // y hy; exists p=> //.
  have hTri := @metric_triangle R E p x y.
  change (is_true (mdist p y < radius p)).
  apply: le_lt_trans hTri _.
  have e0 : radius p = mdist p x+e by rewrite /e addrC subrK.
  by rewrite e0 ltrD2l.
have [d [hd hD]] := @metric_compact_uniform_domain_radius R E A sphere hSC hDomain.
pose e := Order.min (d/2) (r/2).
pose r0 := r-e.
have he : 0 < e by rewrite /e lt_min !divr_gt0 ?ltr0n.
have heq : r/2 < r by rewrite ltr_pdivrMr ?ltr0n // mulrDr !mulr1 ltrDl.
have he1 : e <= r/2 by rewrite /e ge_min lexx orbT.
have hEr : e < r := le_lt_trans he1 heq.
have he2 : e <= d/2 by rewrite /e ge_min lexx.
have hEd : e < d.
  apply: le_lt_trans he2 _.
  by rewrite ltr_pdivrMr ?ltr0n // mulrDr !mulr1 ltrDl.
exists F; split; first by move=> p hp; exact: (set_mem (hF p hp)).
have hr0 : 0 < r0 by rewrite /r0 subr_gt0.
exists r0; split=> //.
split; first by rewrite /r0 ltrBlDr ltrDl.
move=> x hx.
case: (ltP (NX x) r0)=> hX; first by left.
right.
have hx0 : 0 < NX x := lt_le_trans hr0 hX.
pose c := r/(NX x).
pose y : E := c*:x.
have hC0 : 1 <= c by rewrite /c ler_pdivlMr // mul1r; exact: ltW hx.
have hCY : c*NX x = r by rewrite /c divfK // gt_eqF.
have hy : sphere y.
  by change (NX y=r); rewrite /y inner_normZ (ger0_norm (le_trans ler01 hC0)) hCY.
have hDist : mdist y x <= e.
  rewrite inner_metric_distanceE.
  have e0 : y-x = (c-1)*:x by rewrite /y scalerBl scale1r.
  have hc0 : 0 <= c-1 by rewrite subr_ge0.
  rewrite e0 inner_normZ (ger0_norm hc0) mulrBl mul1r hCY.
  by rewrite lerBlDr addrC -lerBlDr; exact: hX.
have [p hp hpx] := hD y x hy (le_lt_trans hDist hEd).
exists p; split=> //.
change (is_true (mdist p x < radius p)) in hpx.
by rewrite metric_sym inner_metric_distanceE in hpx.
Qed.
End BoundaryFiniteVariableCaps.
