(** Giusti (2003), section 10.3, the regular-boundary argument.
    Compare the interior radius at a point of the closed ball
    with its distance to the radial point on the sphere. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateMetric
  FiniteCoordinates InnerMetric InnerNorm InnerNormInequalities
  CoveringFamilyUP MetricClosedBalls SphereIntegralParametric.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryBallInteriorRadius.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation d x y := (@mdist R E x y).
Local Notation B := (@metric_open_ball R E).
Local Notation Z := (0:E).
Variable r : R.
Hypothesis hr : 0 < r.

Theorem giusti_10_13_radial_sphere_distance (x : E) :
  metric_closed_ball Z r x ->
  exists p : E, NX p=r /\ NX (x-p)=r-NX x.
Proof.
move=> hx.
have hXR : NX x <= r by move: hx; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
case: (eqVneq x Z)=> [->|hx0].
- exists (r*:(@coordinate_basis R m ord0) : E).
  rewrite inner_normZ coordinate_basis_inner_norm (ger0_norm (ltW hr)) mulr1.
  split=> //.
  by rewrite inner_norm0 subr0 sub0r inner_normN inner_normZ coordinate_basis_inner_norm (ger0_norm (ltW hr)) mulr1.
have hX : 0 < NX x by rewrite inner_norm_gt0.
pose c := r/NX x.
have hc : 0 <= c := divr_ge0 (ltW hr) (ltW hX).
have hc1 : 1 <= c by rewrite /c (ler_pdivlMr _ _ hX) mul1r.
have hcX : c*NX x=r by rewrite /c divfK ?gt_eqF.
exists (c*:x : E); split; first by rewrite inner_normZ (ger0_norm hc).
have e : x-c*:x=(1-c)*:x by rewrite scalerBl scale1r.
have h1c : 1-c <= 0 by rewrite subr_le0.
rewrite e inner_normZ (ler0_norm h1c).
by rewrite opprB mulrDl mulN1r hcX.
Qed.

Lemma giusti_10_13_interior_ball_inside (x : E) s :
  s <= r-NX x -> B x s `<=` B Z r.
Proof.
move=> hs y hy.
have h0 : NX (y-x)<s by move: hy; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0.
have e : (y:X)=(y-x)+x by rewrite subrK.
apply: le_lt_trans _ _.
- by rewrite {1}e; exact: inner_norm_triangle.
have h1 : NX (y-x)+NX x < s+NX x by rewrite ltrD2r.
apply: lt_le_trans h1 _.
lra.
Qed.

Lemma giusti_10_13_ball_enlarge_to_sphere (x p : E) s a :
  NX (x-p) <= a -> B x s `<=` B p (s+a).
Proof.
move=> ha y hy.
have h0 : NX (y-x)<s by move: hy; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have e : y-p=(y-x)+(x-p) by rewrite addrA subrK.
rewrite e.
exact: le_lt_trans (inner_norm_triangle hX (y-x) (x-p)) (ltr_leD h0 ha).
Qed.
End BoundaryBallInteriorRadius.
