(** MK2, Lemma 4.4. The actual differential of normal
    displacement on the open tube. As in the manuscript, the
    identity (1) is differentiated for the displacement; on the
    tangent plane the restriction of beta(x) is inverted, and on
    the normal directions the differential is the identity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNearestUP HilbertFormCompactness RealNormUP EuclideanHomOperator EuclideanSubmanifoldUP
  GrassmannSubspaces ModuleQuotient SubspaceCarrier TangentConeUP NormalConeUP
  NormDifferentialUP NormDifferentialLocal NormClassOneUP NormRegularity NormClassZeroComposition
  PartialFunctionUP CriticalRelativeDifferentialLaws.
From Federer1959 Require Import NearestPointDisplacements NearestPointNormal.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardFiniteTangentProjectorClass.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightCurvatureSecondForm HeightShapeOperator HeightTube HeightNearestClass HeightNearestIdentity HeightBetaInverse.
From MK2 Require Import ShapeOperatorContraction HeightCurvatureBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightDisplacementDifferential.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation GN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation IP := (@euclidean_inner_product R n).
Local Notation Tan M z := (norm_tangent_cone N M z).
Local Notation Nor M z := (inner_normal_cone N IP M z).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation nu := (@allard_finite_normal_projector R n m).
Local Notation dtau := (@mk2_height_tangent_projector_differential R n m).
Local Notation kappa := (@mk2_height_curvature_bound R n m).
Local Notation U := (@mk2_height_tube R n m).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation alpha := (@mk2_height_normal_displacement R n).
Local Notation Id := (hom_of_linear (linear_id X)).

Theorem mk2_4_4_normal_displacement_differential (M : set X) (x : X) :
  @mk2_4_1_height_setup R n m M -> U M x ->
  let a := npp M x in
  exists (d : partial_function X H) (D : Hom X H) (gamma inv Da : H),
    partial_function_graph (dtau M) a d /\
    (forall u, partial_function_graph d (tau M a u) (D u) /\ gamma u = D u (alpha M x)) /\
    (forall u, Tan M a (gamma u)) /\
    ((ON gamma)%:E <= kappa M * (N (alpha M x))%:E)%E /\
    (forall u, Tan M a u -> Tan M a (inv u) /\
      inv ((tau M a-gamma) u) = u /\ (tau M a-gamma) (inv u) = u) /\
    has_norm_differential N N (U M) (alpha M) x Da /\
    (forall u, Da u = -inv (gamma u) + nu M a u).
Proof.
move=> [hM hK] hx a.
have hNear := (federer1959_nearest_point_specification (mk2_height_tube_nearest hx)).1.
have ha : M a := inner_nearest_member_law hNear.
have hNor : Nor M a (alpha M x) := federer1959_nearest_point_normal hNear.
have [hPC _] := @mk2_height_nearest_class_one R n m M (conj hM hK).
have [DP hDP] := (@norm_class_firstP R X X N N GN GN (U M) (npp M)).1 hPC.
pose L := DP x.
have hL := norm_class_one_differential hDP hx.
have hAlpha := @mk2_height_displacement_differential R n M (U M) x L hL.
have [_ [W [hW [hT hPerp]]]] :=
  @allard_finite_tangent_projector_specification R n m M 2%N a (ltac:(by [])) hM ha.
pose p := tau M a.
have hFix u (hu : grassmann_val W u) : p u = u.
  apply: height_projector_fixed hM ha _.
  by rewrite hW.
have [B hB] := @allard_2_5_1_local_second_fundamental_form R n m M a hM ha.
have [d [D [g [hd [hD [hG [hGT [_ hGN]]]]]]]] :=
  @mk2_height_normal_shape_operator R n m M a (alpha M x) B hM ha hNor hB.
have hUp : (mk2_second_fundamental_form_norm (Tan M a) B <= kappa M)%E.
  rewrite (mk2_4_2_curvature_second_form hM).
  apply: ereal_sup_ubound; right; by exists a,B.
have hprod := @mk2_height_tube_curvature_product R n m M x hK hx.
have hgBound : ((ON g)%:E <= kappa M*(N (alpha M x))%:E)%E.
  apply: le_trans hGN _; apply: lee_wpmul2r hUp.
  by rewrite lee_fin inner_norm_nonnegative.
have hg1 : ON g < 1 by move: (le_lt_trans hgBound hprod); rewrite lte_fin.
have hGp u : g (p u)=g u.
  have he := hD (p u); rewrite (hFix _ (hT u)) in he.
  have hD' := partial_function_single_valued he (hD u).
  by rewrite !hG hD'.
have [V [F [haV [hFC hAgree]]]] := @allard_finite_tangent_projector_class_one R n m M hM a ha.
have hF y (hy:M y) (hyV:V y) := esym (hAgree y hy hyV).2.
have [DF hDF] := (@norm_class_firstP R X H N ON GN GO V F).1 hFC.
have hDFa := norm_class_one_differential hDF haV.
pose A := [set y | U M y /\ V (npp M y)].
have hxA : A x := conj hx haV.
have hAI := @norm_class_zero_composite_interior R X X H N N ON (U M) V (npp M) F
  (norm_class_one_zero hDP) (norm_class_one_zero hDF) x hxA.
have hLA := @norm_differential_restrict R X X N N (U M) A (npp M) x L (fun y hy=>hy.1) hAI hL.
have hA y (hy : A y) := mk2_height_tube_nearest hy.1.
have hTL u := mk2_height_nearest_differential_tangent hA hLA u.
have [e [he heE]] := @critical_relative_differential_from_extension R X H N ON GN GO V M F (tau M)
  a (DF a) ha (fun y hy hyV=>esym (hF y hy hyV)) hDFa.
have heq : e=d := partial_function_single_valued he hd.
have hDLE u : D (L u) = DF a (L u).
  have h := hD (L u).
  rewrite (hFix _ (ltac:(by rewrite -hW; exact: hTL u))) -heq in h.
  exact: esym ((heE _ _).1 h).2.
have hNormal u : p ((Id-L) u) + g (L u) = 0.
  have h := @mk2_height_displacement_normality R n m M A V F x L (DF a)
    hM hA (fun y hy=>hy.2) hF hLA hDFa u.
  by rewrite hG hDLE /p -(hF _ ha haV).
have hGTW u : grassmann_val W (g u) by rewrite -hW; exact: hGT.
have [inv [hInvBound [hInvT hInv]]] := @mk2_height_beta_inverse R n (grassmann_val W) p g hFix hGTW hg1.
have hLW u : grassmann_val W (L u) by rewrite -hW; exact: hTL u.
have hOpp (f : H) v : f (- v) = - f v.
  by rewrite -sub0r (linB (hom_linear f)) (lin0 (hom_linear f)) sub0r.
have hDa u : (Id-L) u = u - L u by rewrite (linB (hom_eval_linear u)) hom_of_linearE.
have hTangent u : grassmann_val W u -> (Id-L) u = - inv (g u).
  move=> hu.
  have hDaW : grassmann_val W ((Id-L) u) by rewrite hDa; exact: subspace_sub hu (hLW u).
  have hBeta : (p-g) ((Id-L) u) = - g u.
    have h := hNormal u.
    have hLu : L u = u - (Id-L) u by rewrite hDa opprB addrC subrK.
    rewrite hLu (linB (hom_linear g)) in h.
    rewrite (linB (hom_eval_linear ((Id-L) u))).
    by apply/eqP; rewrite -addr_eq0 addrAC -addrA h.
  have [hInvDa _] := hInv _ hDaW.
  by rewrite -hInvDa hBeta hOpp.
have hNormalDir v : p v = 0 -> L v = 0.
  move=> hpv.
  have h := hNormal v.
  rewrite hDa (linB (hom_linear p)) hpv (hFix _ (hLW v)) sub0r in h.
  apply: (mk2_height_contraction_fixed_zero hg1).
  by apply/eqP; rewrite -subr_eq0 addrC h.
have hFormula u : (Id-L) u = -inv (g u) + (Id-p) u.
  have hNu : (Id-p) u = u - p u by rewrite (linB (hom_eval_linear u)) hom_of_linearE.
  have hpp : p ((Id-p) u) = 0 by rewrite hNu (linB (hom_linear p)) (hFix _ (hT u)) subrr.
  have hsplit : u = p u + (Id-p) u by rewrite hNu addrC subrK.
  rewrite {1}hsplit (linD (hom_linear (Id-L))) (hTangent _ (hT u)) hGp.
  by rewrite hDa (hNormalDir _ hpp) subr0.
exists d,D,g,inv,(Id-L); split=> //; split; first by move=> u; exact: conj (hD u) (hG u).
split=> //; split=> //; split.
- move=> u hu.
  have huW : grassmann_val W u by rewrite -hW.
  rewrite hW; exact: conj (hInvT u huW) (hInv u huW).
- by split=> // u; rewrite hFormula.
Qed.
End HeightDisplacementDifferential.
