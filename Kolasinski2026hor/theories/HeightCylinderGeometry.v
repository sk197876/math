(** MK2, Remark 4.9. The closed cylinders are cut out by the
    tangent and normal projections. The ball of the inner radius
    lies in the interior, and the cylinders are compact. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals topology normedtype subtype_topology lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric RealNormUP HilbertFormCompactness
  FiniteCoordinates CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact NormMetricScaleContinuity TangentConeBasic MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardProjectionGapDecomposition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightCylinderGeometry.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation G := (projection_grassmann R n m).
Local Notation ident := (hom_of_linear (linear_id X)).
Local Notation pc q := (ident-set_val q).

Definition mk2_closed_cylinder (q : G) (a : E) (r s : R) : set E :=
  [set x | N (set_val q (x-a))<=r /\ N (pc q (x-a))<=s].

Lemma mk2_cylinder_projection_nonexpansion (q : G) (w : X) :
  N (set_val q w)<=N w /\ N (pc q w)<=N w.
Proof.
have hQ := projection_grassmannP q.
exact: (@allard_projector_nonexpansion R n (set_val q)
  (orthogonal_projector_idempotent hQ) (orthogonal_projector_symmetric hQ) w).
Qed.

Lemma mk2_cylinder_strict_interior (q : G) (a x : E) (r s : R) :
  N (set_val q (x-a))<r -> N (pc q (x-a))<s ->
  interior (mk2_closed_cylinder q a r s) x.
Proof.
move=> hx hy.
apply: (metricType_numDomainType.nbhs_mdistP x _).2.
pose e := Num.min (r-N (set_val q (x-a))) (s-N (pc q (x-a))).
have he : 0<e by rewrite /e lt_min !subr_gt0 hx hy.
exists e=> // z hz.
have heq : z-a=(z-x)+(x-a) by rewrite addrA subrK.
have hDist : N (z-x)<e.
  by rewrite (real_seminorm_subtract NX.1); exact: hz.
have [hPz hQz] := mk2_cylinder_projection_nonexpansion q (z-x).
change (N (set_val q (z-a))<=r /\ N (pc q (z-a))<=s).
rewrite heq (linD (hom_linear (set_val q)) (z-x) (x-a))
  (linD (hom_linear (pc q)) (z-x) (x-a)).
split.
- have hT := inner_norm_triangle hP (set_val q (z-x)) (set_val q (x-a)).
  have hU := lt_le_trans hDist (real_minimum_left_bound (r-N (set_val q (x-a))) (s-N (pc q (x-a)))).
  have hSum : N (set_val q (z-x))+N (set_val q (x-a))<=r.
    rewrite -lerBrDr; exact: le_trans hPz (ltW hU).
  exact (le_trans hT hSum).
- have hT := inner_norm_triangle hP (pc q (z-x)) (pc q (x-a)).
  have hU := lt_le_trans hDist (real_minimum_right_bound (r-N (set_val q (x-a))) (s-N (pc q (x-a)))).
  have hSum : N (pc q (z-x))+N (pc q (x-a))<=s.
    rewrite -lerBrDr; exact: le_trans hQz (ltW hU).
  exact (le_trans hT hSum).
Qed.

Lemma mk2_open_ball_in_cylinder (q : G) (a : E) (r : R) :
  metric_open_ball a r `<=` interior (mk2_closed_cylinder q a r r).
Proof.
move=> x hx.
have hX : N (x-a)<r.
  by rewrite (real_seminorm_subtract NX.1); exact: hx.
have [hp hq] := mk2_cylinder_projection_nonexpansion q (x-a).
exact: mk2_cylinder_strict_interior (le_lt_trans hp hX) (le_lt_trans hq hX).
Qed.

Lemma mk2_cylinder_inner_to_outer (q : G) (a : E) (r : R) :
  0<r -> mk2_closed_cylinder q a r r `<=` interior (mk2_closed_cylinder q a (2*r) (2*r)).
Proof.
move=> hr x [hx hy].
have hR : r<2*r by rewrite mulr_natl mulr2n ltrDl.
exact: mk2_cylinder_strict_interior (le_lt_trans hx hR) (le_lt_trans hy hR).
Qed.

Lemma mk2_closed_cylinder_compact (q : G) (a : E) (r s : R) :
  compact (mk2_closed_cylinder q a r s).
Proof.
pose C := mk2_closed_cylinder q a r s.
have hLin (L : H) (hL : forall z, N (L z)<=N z) :
    continuous (fun x : E=>(L (x-a) : E)).
  apply: (@metric_fixed_lipschitz_continuous R E E _ 1 ler01)=> u v.
  change (N (L (u-a)-L (v-a))<=1*N (u-v)).
  by rewrite mul1r -(linB (hom_linear L)) opprB addrA subrK.
have hProj (w : X) : N (set_val q w)<=N w := (mk2_cylinder_projection_nonexpansion q w).1.
have hQ (w : X) : N (pc q w)<=N w := (mk2_cylinder_projection_nonexpansion q w).2.
have he : C = (fun x : E=>(set_val q (x-a) : E)) @^-1` metric_closed_ball (0:E) r
   `&` (fun x : E=>(pc q (x-a) : E)) @^-1` metric_closed_ball (0:E) s.
  apply/seteqP; split=> x hx.
  - change (N (0-set_val q (x-a))<=r /\ N (0-pc q (x-a))<=s).
    by rewrite !sub0r !inner_normN.
  - change (N (0-set_val q (x-a))<=r /\ N (0-pc q (x-a))<=s) in hx.
    by rewrite !sub0r !inner_normN in hx.
have hC : closed C.
  rewrite he; apply: closedI.
  - apply: (@preimage_closed E E (fun x : E=>(set_val q (x-a) : E))
      (metric_closed_ball (0:E) r)).
    + by move=> x _; exact: hLin _ hProj x.
    + exact: metric_closed_ball_closed.
  - apply: (@preimage_closed E E (fun x : E=>(pc q (x-a) : E))
      (metric_closed_ball (0:E) s)).
    + by move=> x _; exact: hLin _ hQ x.
    + exact: metric_closed_ball_closed.
apply: (subclosed_compact hC (@euclidean_closed_metric_ball_compact R n a (r+s))).
move=> x [hx hy].
change (N (a-x)<=r+s).
rewrite (real_seminorm_subtract NX.1).
pose p := set_val q (x-a).
pose w := pc q (x-a).
have hEq : x-a=p+w.
  by rewrite /p /w (linB (hom_eval_linear _)) hom_of_linearE [set_val q (x-a)+_]addrC subrK.
rewrite hEq.
have hSum : N p+N w<=r+s := lerD hx hy.
exact (le_trans (inner_norm_triangle hP p w) hSum).
Qed.
End HeightCylinderGeometry.
