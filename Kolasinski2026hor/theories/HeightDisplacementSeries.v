(** MK2, Remark 4.5. The inverse-beta correction in the
    displacement differential equals the series of
    positive powers of the shape operator. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNearestUP EuclideanHomOperator EuclideanEndomorphismAlgebra AlgebraPowers
  NormMetric NormDifferentialUP GrassmannSubspaces ModuleQuotient SubspaceCarrier TangentConeUP
  PartialFunctionUP.
From Allard Require Import AllardFiniteTangentProjector.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightCurvatureSecondForm HeightTube HeightNearestClass HeightDisplacementDifferential HeightNeumannSeries.
From MK2 Require Import HeightCurvatureBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightDisplacementSeries.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation J := (Hom X H).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation O := (real_norm_metric_space (@euclidean_operator_norm_is_norm R n n)).
Local Notation A := (@euclidean_endomorphism_algebra R n).
Local Notation U := (@mk2_height_tube R n m).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation alpha := (@mk2_height_normal_displacement R n).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation nu := (@allard_finite_normal_projector R n m).
Local Notation dtau := (@mk2_height_tangent_projector_differential R n m).
Local Notation kappa := (@mk2_height_curvature_bound R n m).
Local Notation Tan M z := (norm_tangent_cone N M z).

Theorem mk2_4_5_normal_displacement_inverse_series (M : set X) (x : X) :
  @mk2_4_1_height_setup R n m M -> U M x ->
  let a := npp M x in
  exists (d : partial_function X H) (D : J) (gamma inv Da : H),
    partial_function_graph (dtau M) a d /\
    (forall u, partial_function_graph d (tau M a u) (D u) /\ gamma u = D u (alpha M x)) /\
    (forall u, Tan M a (gamma u)) /\
    ((ON gamma)%:E <= kappa M * (N (alpha M x))%:E)%E /\
    (forall u, Tan M a u -> Tan M a (inv u) /\
      inv ((tau M a-gamma) u) = u /\ (tau M a-gamma) (inv u) = u) /\
    has_norm_differential N N (U M) (alpha M) x Da /\
    (forall u, Da u = -inv (gamma u) + nu M a u) /\
    (fun k : nat => (\sum_(i<k) @algebra_power R A gamma i.+1 : O)) @ \oo -->
      (hom_comp inv gamma : O).
Proof.
move=> hSetup hx a.
have [d [D [g [j [Da [hd [hD [hg [hBound [hJ [hDa hDA]]]]]]]]]]] :=
  @mk2_4_4_normal_displacement_differential R n m M x hSetup hx.
have hNear := (federer1959_nearest_point_specification (mk2_height_tube_nearest hx)).1.
have ha : M a := inner_nearest_member_law hNear.
have [_ [W [hW _]]] :=
  @allard_finite_tangent_projector_specification R n m M 2%N a (ltac:(by [])) hSetup.1 ha.
have hProd := @mk2_height_tube_curvature_product R n m M x hSetup.2 hx.
have hg1 : ON g < 1 by move: (le_lt_trans hBound hProd); rewrite lte_fin.
have hpW u (hu : grassmann_val W u) : tau M a u = u.
  apply: height_projector_fixed hSetup.1 ha _; by rewrite hW.
have hgW u : grassmann_val W (g u) by rewrite -hW.
have hjW u (hu : grassmann_val W u) : j ((tau M a-g) u) = u.
  have huT : Tan M a u by rewrite hW.
  exact: (hJ u huT).2.1.
exists d,D,g,j,Da; do 7 (split=> //).
exact: (@mk2_height_beta_inverse_neumann R n (grassmann_val W) (tau M a) g j hpW hgW hjW hg1).
Qed.
End HeightDisplacementSeries.
