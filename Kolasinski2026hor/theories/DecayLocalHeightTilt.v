(** Kolasiński, Lemma 9.14, eq:psi-beta. Apply the ambient
    estimate to a compact cut of the local varifold. The two excesses
    are formed on the half and full cylinders, respectively. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates HomInner EuclideanHomOperator MetricSubsetBackground
  OrthogonalMaps AdjointUP NormDifferentialUP EuclideanSubmanifoldUP.
From Federer1959 Require Import ReachDefinition PositiveReachClosed DistanceLipschitz
  NearestPointContinuity NearestPointDisplacements.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalFirstVariation AllardFirstVariationFunctional AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From MK2 Require Import HeightCurvatureBound HeightCylinderGeometry Section8FieldTiltMeasures
  DecayExcess DecaySetupScalars DecayComparisonHeightTiltCylinder DecayLocalComparisonExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayLocalHeightTilt.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation H := (Hom (E n) (E n)).
Local Notation Y := (inner_metric_space (hom_inner_productP (IP n) (IP n) (@coordinate_basisP R n))).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (U : set (X n)) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variables (T : GA) (p : Hom (E n) (E k)) (j : Hom (E k) (E n)).
Variables (A : set (X k)) (t : X k -> GA) (s : R).
Variables (w : E k -> E n) (Dw : E k -> Hom (E k) (E n)).
Local Notation M := (w @` setT).
Local Notation C r := (@mk2_closed_cylinder R n k T (0:X n) r r).
Local Notation tangent := (@allard_finite_tangent_projector R n k M).
Local Notation distance := (@federer1959_distance R n M).
Local Notation nearest := (@federer1959_nearest_point R n M).
Local Notation psi := (fine (@mk2_9_8_psi R k l U T (0:X n) (s/2) V p A t)).
Local Notation beta := (fine (@mk2_9_8_beta R k l U T (0:X n) s V M)).

Theorem mk2_9_14_local_height_controls_comparison_tilt :
  (0 < k < n)%N -> 0 < s -> C (2*s) `<=` U ->
  allard_local_varifold V -> @allard_local_total_first_variation R n k U V U = 0%E ->
  @is_euclidean_submanifold R n k 2 M ->
  is_orthogonal_map (@euclidean_inner_product R k) (@euclidean_inner_product R n) (hom_as_linear j) ->
  is_adjoint (@euclidean_inner_product R k) (@euclidean_inner_product R n) (hom_as_linear j) (hom_as_linear p) ->
  cancel w p -> (forall x y, N n ((w x-j x)-(w y-j y)) <= (1/16)*N k (x-y)) ->
  (forall x, has_norm_differential (N k) (N n) setT w x (Dw x)) ->
  (forall x y, @euclidean_operator_norm R k n (Dw x-Dw y) <= (16*s)^-1*N k (x-y)) ->
  continuous (fun z : X n => (tangent (w (p z)) : Y)) ->
  (forall z, C (s/2) z -> A (p z) /\ tangent (w (p z)) = (set_val (t (p z)) : H)) ->
  (@mk2_height_curvature_bound R n k M <= ((16*s)^-1)%:E)%E ->
  ((16*s)%:E <= @federer1959_reach R n M)%E ->
  (forall z, M z -> N k (p z) < 3*s/2 -> @allard_is_finite_mean_curvature R n k M z 0) ->
  (forall z, C s z -> [ /\ federer1959_unp M z,
    (distance z <= (17*s/16)%:E)%E & N k (p (nearest z)) < 3*s/2 ]) ->
  psi <= @mk2_9_2_height_tilt_constant R n k*beta.
Proof.
move=> dim s0 cut_U is_V stationary manifold is_j adjoint retract slope diff curvature
  continuous_tangent chart K reach minimal near.
pose L := C (2*s).
pose W := interior L.
pose cut := @allard_local_base_cut R n k U V L.
have compact_L := @mk2_closed_cylinder_compact R n k T (0:X n) (2*s) (2*s).
have is_cut := @allard_local_base_cut_varifold R n k U V L is_V compact_L cut_U.
have C_W : C s `<=` W := @mk2_cylinder_inner_to_outer R n k T (0:X n) s s0.
have C_L := subset_trans C_W (@interior_subset (X n) L).
have half_positive : 0 < s/2 by rewrite divr_gt0 ?ltr0n.
have half_full : C (s/2) `<=` C s.
  exact: subset_trans (@mk2_cylinder_inner_to_outer R n k T (0:X n) (s/2) half_positive)
    (ltac:(by rewrite [2*(s/2)]mulrC divfK ?pnatr_eq0; exact: interior_subset)).
have stationary_cut := @mk2_9_14_stationary_local_comparison_cut R k l U V L W
  is_V compact_L cut_U (fun _ hz => hz) stationary.
have field := @mk2_field_squared_tilt_weight_continuous R n k (fun z => tangent (w (p z))) continuous_tangent.
have heights := @mk2_9_14_height_controls_cylinder_graph_tilt R n k cut T p j w Dw W s
  dim s0 manifold is_j adjoint retract slope diff curvature field K (open_interior L) C_W is_cut
  stationary_cut reach minimal near.
have nonempty : M !=set0 by exists (w 0); exists 0.
have closed_M : closed (M : set (X n)).
  apply: federer1959_4_2_positive_reach_closed.
  exact: lt_le_trans (ltac:(by rewrite lte_fin mulr_gt0 ?ltr0n) : (0 < (16*s)%:E)%E) reach.
have tilt_eq := @mk2_9_14_local_cylinder_tilt_agreement R k l U V T p A t L M w s
  is_V compact_L cut_U (subset_trans half_full C_L) chart.
have finite_near z : C s z -> federer1959_unp M z /\ distance z \is a fin_num.
  move=> Cz; have [unique _ _] := near z Cz.
  exact: (conj unique (@federer1959_4_8_1_distance_finite R n M closed_M nonempty z)).
have height_eq := @mk2_9_14_local_cylinder_height_agreement R k l U V T L M s
  is_V compact_L cut_U C_L finite_near.
by rewrite tilt_eq height_eq.
Qed.

End DecayLocalHeightTilt.
