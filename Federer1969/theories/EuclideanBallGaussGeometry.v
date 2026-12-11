(** Federer (1969), 5.2.8(1), pp. 543–544. The two spheres in
    the annular boundary formula are the class-one boundaries of
    the corresponding open balls, to which 4.1.31 applies. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerMetric InnerNormDifferential InnerNormTopologyAdapters
  HilbertFormCompactness FiniteNormEquivalence RealNormUP NormMetric
  MetricClosedBalls EuclideanNormClosedBalls EuclideanNormSetDistance
  EuclideanDistanceTubeBasic EuclideanDistanceTubeBoundary CoveringFamilyUP CoveringFamilyLaws MetricBoundedClosureLaws
  EuclideanOneCoordinate EuclideanOneNormDifferential ScalarEuclideanDifferentialTarget
  NormDifferentialUP NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityLinearMaps
  EuclideanSquaredNormAnalytic NormAnalyticLocal ScalarPowerDifferentialComposition
  EuclideanSubmanifoldUP RegularFibreSubmanifold.
From Federer Require Import TensorUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EuclideanBallGaussGeometry.
Variable R : realType.
Variable j : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation hip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hip).
Local Notation hNX := (inner_norm_real_norm hip).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space hip).
Local Notation A := (fun r : R => [set x : X | NX x < r]).
Local Notation C := (fun r : R => @metric_closed_ball R XT 0 r).
Local Notation S := (fun r : R => [set x : X | NX x = r]).

(** Source for [euclidean_origin_ball_closure]: Federer 5.2.8(1),
    p. 544. The open ball and its closure have the strict and weak
    norm bounds respectively. Apply the exact distance-tube closure
    of 3.2.35 to the singleton centre. *)
Theorem euclidean_origin_ball_closure r :
  0 < r -> @closure XT (A r) = C r.
Proof.
move=> hr.
have hTop : @closure XT (A r) = @closure IT (A r).
  apply/seteqP; split=> x hx U hU; apply: hx.
  - exact: (inner_real_norm_same_nbhs hip x U).1 hU.
  - exact: (inner_real_norm_same_nbhs hip x U).2 hU.
rewrite hTop (@euclidean_norm_closed_ballE R n 0 r).
have hClose := @euclidean_distance_tube_closure R n [set 0] NX r
  (ex_intro _ 0 erefl) (@euclidean_norm_set_distance R n) hr.
rewrite hClose; apply/seteqP; split=> x.
- change (NX x <= r -> NX (x - 0) <= r); by rewrite subr0.
- change (NX (x - 0) <= r -> NX x <= r); by rewrite subr0.
Qed.

(** Source for [origin_ball_closed_iff]: Federer 5.2.8(1),
    p. 544. Distance from the origin equals the Euclidean norm. *)
Local Lemma origin_ball_closed_iff r x : C r x <-> NX x <= r.
Proof.
change (mdist (0 : XT) (x : XT) <= r <-> NX x <= r).
by rewrite real_norm_metric_distanceE sub0r (real_seminorm_negate hNX.1).
Qed.

(** Source for [euclidean_origin_ball_shell]: Federer 5.2.8(1),
    p. 544. The closed radius-r ball differs from its open part
    exactly by the radius-r sphere. *)
Lemma euclidean_origin_ball_shell r : C r `\` A r = S r.
Proof.
apply/seteqP; split=> x.
- move=> [hx hOpen].
  have hNorm := (origin_ball_closed_iff r x).1 hx.
  change (NX x = r); apply/eqP.
  rewrite eq_le hNorm /= leNgt; exact/negP.
- move=> hx; change (NX x = r) in hx; split.
  + apply: (origin_ball_closed_iff r x).2; by rewrite hx.
  + move=> hOpen; change (is_true (NX x < r)) in hOpen.
    by rewrite hx ltxx in hOpen.
Qed.

(** Source for [euclidean_origin_sphere_class_one]: Federer 5.2.8(1),
    p. 544. The sphere has the class-one hypersurface geometry
    required in 4.1.31. The squared norm supplies a regular level
    in the one-coordinate target of 3.2.28(1). *)
Theorem euclidean_origin_sphere_class_one r :
  0 < r -> @is_euclidean_submanifold R n j 1 (S r).
Proof.
move=> hr.
pose Y := R_n R 1.
pose NY := inner_norm (@euclidean_inner_productP R 1).
pose hNY := inner_norm_real_norm (@euclidean_inner_productP R 1).
pose NS := fun t : R^o => `|t|.
pose hNS := @scalar_absolute_value_norm R.
pose E := @euclidean_one_embed R.
pose L : Hom R^o Y := scalar_euclidean_target_hom (hom_of_linear (linear_id R^o)).
have hL : norm_bounded_linear NS NY L.
  exists 1; split; first exact: ler01.
  move=> t; change (NY (E t) <= 1 * `|t|).
  by rewrite /NY euclidean_one_norm_coordinate /E /euclidean_one_embed ffunE mul1r.
pose sq x := (NX x)^+2.
pose F x := E (sq x).
have hSq := (@norm_analytic_class_all_orders R X R^o NX NS hNX hNS setT sq
  (@euclidean_squared_norm_analytic R n)) 1%N.
have hF : norm_class hNX hNY (fun _ => True) F 1%N :=
  @norm_class_postcompose_linear R X R^o Y NX NS NY hNX hNS hNY setT sq L 1%N hL hSq.
have [D hD] := (norm_class_firstP hNX hNY setT F).1 hF.
have hLevel x : F x = E (r^+2) <-> NX x = r.
  split; last by move=> hx; rewrite /F /sq hx.
  move=> hx.
  have hSqEq := congr1 (@euclidean_one_project R) hx.
  rewrite /F /E !euclidean_one_embedK /sq in hSqEq.
  have hNonnegative := inner_norm_nonnegative hip x.
  move/eqP: hSqEq.
  by rewrite (eqrXn2 (ltn0Sn 1) hNonnegative (ltW hr)) => /eqP.
have hOnto x (hx : F x = E (r^+2)) y : exists z, D x z = y.
  have hRadius := (hLevel x).1 hx.
  have hNonzero : x != 0.
    apply/eqP=> hZero; rewrite hZero inner_norm0 in hRadius.
    by move: hr; rewrite -hRadius ltxx.
  have hSd := @norm_scalar_power_differential_composition R X NX hNX setT NX x
    (inner_norm_gradient hip x) 2%N (@inner_norm_differential R X _ hip x hNonzero).
  have hFd := @scalar_euclidean_target_differential R X NX setT sq x _ hSd.
  have hActual := norm_differential_unique hNX hNY (norm_class_one_differential hD I) hFd.
  have hAlong : D x x = E (2 * r^+2).
    rewrite hActual.
    change (E (((2%:R * NX x ^+ 1) *: inner_norm_gradient hip x) x) = E (2 * r^+2)).
    rewrite hom_scaleE expr1.
    change (E ((2 * NX x) * ((NX x)^-1 * euclidean_inner_product x x)) = E (2 * r^+2)).
    rewrite -[euclidean_inner_product x x](inner_norm_sqr hip x) hRadius.
    have hEq : (2 * r) * (r^-1 * r^+2) = 2 * r^+2.
      by rewrite mulrA -[(2 * r) * r^-1]mulrA mulfV ?(lt0r_neq0 hr) ?mulr1.
    by rewrite hEq.
  have hDen : 0 < 2 * r^+2 by apply: mulr_gt0 (exprn_gt0 2 hr); rewrite ltr0n.
  have hScale (a : R) : D x (a *: x) = a *: D x x.
    change (hom_as_linear (D x) (a *: x) = a *: hom_as_linear (D x) x).
    by rewrite linearZ.
  exists ((euclidean_one_project y / (2 * r^+2)) *: x).
  rewrite hScale hAlong.
  apply/ffunP=> i.
  rewrite /E /euclidean_one_embed !ffunE /euclidean_one_project (ord1 i).
  change (y ord0 / (2 * r^+2) * (2 * r^+2) = y ord0).
  by rewrite divfK ?(gt_eqF hDen).
have hManifold := @regular_fibre_submanifold R n 1 1 F D (E (r^+2))
  (leqnn 1) hF hD hOnto.
have hSphere : [set x | F x = E (r^+2)] = S r.
  apply/seteqP; split=> x; [exact: (hLevel x).1 | exact: (hLevel x).2].
by rewrite hSphere subn1 in hManifold.
Qed.

(** Source for [euclidean_origin_ball_gauss_geometry]: Federer
    5.2.8(1), p. 544. The exact sphere, openness, boundedness and
    class-one boundary meet the ball hypotheses for 4.1.31. *)
Theorem euclidean_origin_ball_gauss_geometry r :
  0 < r ->
  @open XT (A r) /\ @metric_set_bounded R XT (A r) /\
  (exists x, A r x) /\
  (@closure XT (A r) `\` A r = S r) /\
  (C r `\` A r = S r) /\
  @is_euclidean_submanifold R n j 1 (@closure XT (A r) `\` A r).
Proof.
move=> hr.
have hOpen := @euclidean_distance_tube_open R n [set 0] NX r (@euclidean_norm_set_distance R n).
have hClosure := euclidean_origin_ball_closure hr.
have hSphere : @closure XT (A r) `\` A r = S r by rewrite hClosure euclidean_origin_ball_shell.
split; first exact: (inner_norm_openP hip (A r)).1 hOpen.
split.
- apply: (@metric_bounded_subset R XT (A r) (C r));
    last exact: covering_closed_ball_bounded (ltW hr).
  move=> x hx; apply: (origin_ball_closed_iff r x).2.
  exact: ltW hx.
split; first by exists 0; change (is_true (NX 0 < r)); rewrite inner_norm0.
split; first exact hSphere.
split; first exact: euclidean_origin_ball_shell.
by rewrite hSphere; exact: euclidean_origin_sphere_class_one.
Qed.
End EuclideanBallGaussGeometry.
