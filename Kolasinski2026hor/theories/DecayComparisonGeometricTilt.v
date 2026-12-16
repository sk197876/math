(** Kolasiński, Lemma 9.14. Apply Remark 4.9 to the comparison
    graph at half the radius. The nearest points of the outer
    cylinder lie on the minimal part of the cutoff graph. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNearestUP MeasureUP MeasureIntegralUP SummableRealFunctionUP
  ExtendedPositivePower EuclideanSubmanifoldUP.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional AllardFiniteMeanCurvature.
From MK2 Require Import HeightCurvatureBound HeightCylinderGeometry HeightCylinderIntegrals HeightCylindricalTilt.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonGeometricTilt.
Variables (R : realType) (n k : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X := (inner_metric_space (IP n)).
Local Notation E d := (R_n R d).
Local Notation GB := (grassmann_bundle R n k).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)).
Variables (V : set GB -> \bar R) (M W : set X) (s : R).
Local Notation C r := (@mk2_closed_cylinder R n k T (0:X) r r).
Local Notation reach := (@federer1959_reach R n M).
Local Notation nearest := (@federer1959_nearest_point R n M).
Local Notation distance := (@federer1959_distance R n M).
Local Notation norm_p := (inner_norm (IP k)).
Local Notation root a := (extended_positive_power a (1/2)).

Theorem mk2_9_14_geometric_tilt_on_half_cylinder :
  (0 < k < n)%N -> 0 < s -> M !=set0 -> @is_euclidean_submanifold R n k 2 M ->
  (@mk2_height_curvature_bound R n k M <= ((16*s)^-1)%:E)%E ->
  open W -> C s `<=` W -> is_varifold V -> is_stationary_in V W ->
  ((16*s)%:E <= reach)%E ->
  (forall z, M z -> norm_p (p z) < 3*s/2 -> @allard_is_finite_mean_curvature R n k M z 0) ->
  (forall z, C s z -> [ /\ federer1959_unp M z,
    (distance z <= (17*s/16)%:E)%E & norm_p (p (nearest z)) < 3*s/2 ]) ->
  exists t h : \bar R,
    is_measure_integral V (real_total_integrand (mk2_tilt_on_closed M (C (s/2)))) t /\
    is_measure_integral (varifold_weight V) (real_total_integrand (mk2_height_on_closed M (C s))) h /\
    (root t <= (2*(4+n%:R)/s)%:E*root h)%E.
Proof.
move=> dim s0 nonempty manifold curvature open_W included is_V stationary reach_bound minimal near.
have half_positive : 0 < s/2 by rewrite divr_gt0 ?ltr0n.
have twice : 2*(s/2) = s by rewrite mulrC divfK ?pnatr_eq0.
have setup : @mk2_4_1_height_setup R n k M.
  split; first exact manifold.
  exact: le_lt_trans curvature (ltry _).
have half_reach z : interior (C (2*(s/2))) z -> (distance z <= (1/2:R)%:E*reach)%E.
  rewrite twice=> hz.
  have [_ below _] := near z (@interior_subset X (C s) z hz).
  apply: le_trans below _.
  have constant : 17*s/16 <= (1/2)*(16*s) by nra.
  have finite_bound : ((17*s/16)%:E <= (1/2:R)%:E*(16*s)%:E)%E by rewrite -EFinM lee_fin.
  have half0 : (0 <= (1/2:R)%:E)%E by rewrite lee_fin divr_ge0 ?ler0n.
  have enlarged := lee_wpmul2l half0 reach_bound.
  exact: le_trans finite_bound enlarged.
have flat z : interior (C (2*(s/2))) z -> @allard_is_finite_mean_curvature R n k M (nearest z) 0.
  rewrite twice=> hz.
  have [unp_z _ base] := near z (@interior_subset X (C s) z hz).
  exact: minimal _ (inner_nearest_member_law (federer1959_nearest_point_specification unp_z).1) base.
have [ _ _ [t [h [I_t [I_h bound]]]] ] := @mk2_4_9_cylindrical_tilt_height R n k V M W T (0:X) (s/2)
  dim half_positive nonempty setup open_W (ltac:(by rewrite twice)) is_V stationary half_reach flat.
have scale : (4+n%:R)/(s/2) = 2*(4+n%:R)/s.
  rewrite invfM invrK; ring.
rewrite twice in I_h.
rewrite scale in bound.
by exists t, h.
Qed.

End ComparisonGeometricTilt.
