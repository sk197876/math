(** Federer (1959), supporting 4.8(6), p. 437. In a ball in the
    open uniqueness domain off the set, an attained unit ascent
    lies on the ray from the nearest point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerCauchy InnerMetric InnerNearestUP
  NormDifferentialUP NormDifferentialLocal NormMetric HilbertFormCompactness MetricClosedBalls RealNormUP
  NormBoundedLinearTopology InnerNormTopologyAdapters.
From Federer1959 Require Import ReachDefinition DistanceLipschitz NearestPointDisplacements
  NearestPointContinuity.
From Federer1959 Require Import NearestDistanceGradient NearestDistanceSquareDifferential
  UnitGradientBallAscent.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NearestRayStep.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation S := (real_norm_metric_space NX).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation unp := (@federer1959_unp R n).
Local Notation d A x := (fine (@federer1959_distance R n A x)).
Local Notation grad := (@federer1959_distance_gradient R n).

Lemma federer1959_nearest_ray_local_step (A : set E) (x a : E) (r : R) :
  closed A -> 0<r ->
  federer1959_unique_nearest A x a ->
  0<d A x ->
  metric_closed_ball x r `<=` [set z | unp A z /\ 0<d A z /\ norm_domain_interior N (unp A) z] ->
  federer1959_unique_nearest A (x+r*:grad A x) a.
Proof.
move=> hC hr hNear hPos hBall.
have ha := inner_nearest_member_law hNear.1.
have hA : A !=set0 by exists a.
pose f (z : E) := d A z.
pose G := [set z : E | unp A z /\ 0<d A z /\ norm_domain_interior N (unp A) z].
have hD (z : E) (hz : G z) : N (grad A z) = 1 /\
  has_norm_differential N (fun t : R^o=>`|t|) G f z
    (@federer1959_distance_gradient_covector R n (grad A z)).
  have [hU [hPz hInt]] := hz; split.
  - exact: federer1959_distance_gradient_norm hU hPz.
  - have hDz := @federer1959_4_8_5_distance_differential R n A z hC hA hInt hPz.
    apply: (norm_differential_restrict (fun w (hw : G w)=>conj hw.1 hw.2.1) _ hDz).
    have [e [he hRem]] := norm_differential_interior hDz.
    have hi w : norm_domain_interior N (unp A) w <->
      nbhs (w : real_norm_metric_space NX) (unp A).
      exact: norm_domain_interior_neighbourhood NX _ _.
    have hOpen : open ([set w | norm_domain_interior N (unp A) w] : set (real_norm_metric_space NX)).
      have heq : ([set w | norm_domain_interior N (unp A) w] : set (real_norm_metric_space NX)) =
        interior (unp A : set S) by apply: funext=> w; exact/propext/hi.
      by rewrite heq; exact: open_interior.
    have [t [ht hT]] := (norm_domain_interior_neighbourhood NX _ z).2 (open_nbhs_nbhs (conj hOpen hInt)).
    exists (Num.min e t); split; first by rewrite lt_min he ht.
    by move=> w; rewrite lt_min=> /andP [hw hw']; have [hU' hP'] := hRem _ hw; split=> //; split; [exact: hP'|exact: hT _ hw'].
have [z [hz hRise]] := @federer1959_unit_gradient_ball_ascent R n G f (grad A) x r hr hBall
  (@federer1959_4_8_1_distance_lipschitz R n A hC hA) hD.
have hDua := (@federer1959_distance_nearest R n A x a ha).2 hNear.1.
have hdx : N (x-a)=d A x by rewrite hDua.
have hL := @federer1959_distance_upper R n A z a ha.
have hFin := @federer1959_4_8_1_distance_finite R n A hC hA z.
rewrite -(fineK hFin) lee_fin in hL.
have hR : N (z-x)<=r.
  change (is_true (N (x-z)<=r)) in hz.
  by rewrite (real_seminorm_subtract NX.1).
pose u := z-x.
pose v := x-a.
have hSum : z-a=u+v by rewrite /u /v addrA subrK.
have hW : N (u+v)<=N u+N v := inner_norm_triangle hP u v.
rewrite /f in hRise.
have hB : d A x+r <= N (u+v) by move: hL; rewrite hRise hSum.
have hu : N u=r by change (is_true (N u<=r)) in hR; change (N v=d A x) in hdx; lra.
have hv : N v=d A x := hdx.
have hUV : N (u+v)=r+d A x by rewrite hu hv in hW; lra.
have hSquare : P u v=r*d A x.
  have he : N (u+v)^+2=N u^+2+2*P u v+N v^+2.
    rewrite !inner_norm_sqr (bilDl (inner_bilinear hP) u v (u+v))
      (bilDr (inner_bilinear hP) u u v) (bilDr (inner_bilinear hP) v u v).
    rewrite (inner_symmetric hP v u); lra.
  rewrite hUV hu hv in he; nra.
have hvN : v!=0 by rewrite -(@inner_norm_eq0 _ _ _ hP) hv gt_eqF.
have hVV : P v v=(d A x)^+2 by rewrite -(inner_norm_sqr hP v) hv.
have hCau : (P u v)^+2 = (P u u)*(P v v).
  by rewrite -(inner_norm_sqr hP u) hVV hu hSquare exprMn.
have hProj := (inner_cauchy_equality hP u hvN).1 hCau.
have hGua : npp A x=a := hNear.2 _ (federer1959_nearest_point_specification (ex_intro _ a hNear)).1.
have hCoef : P u v / P v v = r*(d A x)^-1.
  by rewrite hSquare hVV; field; rewrite ?gt_eqF.
have hZ : z=x+r*:grad A x.
  rewrite /federer1959_distance_gradient hGua scalerA -hCoef -hProj /u [x+(z-x)]addrC subrK.
  by [].
rewrite -hZ.
have hEq : federer1959_distance A z=(N (z-a))%:E.
  rewrite -(fineK hFin) hRise hSum hUV addrC.
  by [].
have hNearest := (@federer1959_distance_nearest R n A z a ha).1 hEq.
have [b [hNb hUnique]] := (hBall _ hz).1.
split=> // q hq; by rewrite (hUnique q hq) (hUnique a hNearest).
Qed.
End NearestRayStep.
