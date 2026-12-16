(** MK2, Remark 4.2. At a submanifold point the first
    differential of the nearest-point map is the tangent
    projector. Its second differential in a tangent
    direction equals the relative projector differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNearestUP HilbertFormCompactness RealNormUP EuclideanHomOperator
  InnerProductUP EuclideanBlockLinearMaps GrassmannSubspaces ModuleQuotient SubspaceCarrier FiniteCoordinates NormFiniteLinearBound EuclideanSubmanifoldUP
  NormDifferentialUP NormClassOneUP NormRegularity NormClassOneFiniteAssembly
  NormClassOneRestriction NormClassZeroComposition PartialFunctionUP TangentConeUP
  CriticalRelativeDifferentialLaws.
From Federer1959 Require Import NearestPointDisplacements.
From Allard Require Import AllardFiniteTangentProjector AllardFiniteTangentProjectorClass.
From Federer1959 Require Import NearestPointContinuity NearestPointNormalGraph.
From MK2 Require Import HeightLocalNearestClass HeightNearestIdentity HeightNearestSecondDifferential HeightCurvatureSecondForm HeightProjectorPairings.
From MK2 Require Import HeightCurvatureBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightNearestProjector.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R (n+n)).
Local Notation H := (Hom X X).
Local Notation J := (Hom X H).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation GN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation dtau := (@mk2_height_tangent_projector_differential R n m).
Local Notation Tan M z := (norm_tangent_cone (N n) M z).
Local Notation Unp := (@federer1959_unp R n).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation zeta := (@federer1959_nearest_normal_graph R n).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation first := (@euclidean_first_block_map R n n).

Theorem mk2_4_2_nearest_projector (M : set X) (a : X) :
  @mk2_4_1_height_setup R n m M -> M a ->
  exists (A : set X) (Dp : X -> H) (Hess : J) (d : partial_function X H),
    A a /\ (forall x, A x -> Unp M x) /\
    is_norm_class_one_field (N n) (N n) A (npp M) Dp /\
    Dp a = tau M a /\ has_norm_differential (N n) ON A Dp a Hess /\
    (forall u v, Hess u v = Hess v u) /\
    partial_function_graph (dtau M) a d /\
    (forall u, Tan M a u -> partial_function_graph d u (Hess u)).
Proof.
move=> hSetup ha; have hM := hSetup.1.
have [V [haV [hV hZ]]] := @mk2_height_local_nearest_graph_class R n m M a hSetup ha.
have hZ1 := (@norm_class_firstP R X Z (N n) (N (n+n)) (GN n) (GN (n+n)) V (zeta M)).1 hZ.
have hL := @norm_finite_linear_bounded R Z X (N (n+n)) (N n) (GN (n+n)) (GN n)
  (n+n) (@coordinate_basis R (n+n)) (@coordinate_basisP R (n+n)) first.
have hProj := @norm_class_one_bounded_postcompose R X Z X (N n) (N (n+n)) (N n)
  (GN n) (GN (n+n)) (GN n) V (zeta M) first hL hZ1.
have hPP := @norm_class_one_domain_agreement R X X (N n) (N n) (GN n) (GN n) V
  (fun x=>first (zeta M x)) (npp M)
  (fun x hx=>(federer1959_nearest_normal_graph_blocks M x).1) hProj.
have [Dp hDp] := hPP.
have [B [F [haB [hFC hAgreement]]]] := @allard_finite_tangent_projector_class_one R n m M hM a ha.
have hF x (hx : M x) (hBx : B x) := esym (hAgreement x hx hBx).2.
have [DF hDF] := (@norm_class_firstP R X H (N n) ON (GN n) GO B F).1 hFC.
pose p := npp M.
pose A := [set x | V x /\ B (p x)].
have hpa : p a = a := mk2_height_nearest_at_member ha.
have haA : A a by split=> //; rewrite hpa.
have hAI x (hx : A x) : norm_domain_interior (N n) A x.
  exact (@norm_class_zero_composite_interior R X X H (N n) (N n) ON V B p F
    (norm_class_one_zero hDp) (norm_class_one_zero hDF) x hx).
have hA x (hx : A x) : Unp M x := hV x hx.1.
have hB x (hx : A x) : B (p x) := hx.2.
have hDpA := @norm_class_one_field_open_restriction R X X (N n) (N n) V A p Dp
  (fun x hx=>hx.1) hAI hDp.
have [hT [Hess [hH hValues]]] :=
  @mk2_height_nearest_second_differential_at_member R n m M A B F Dp DF a
    hM ha haA hA hB hF hDpA hDF.
have [d [hd hdE]] := @critical_relative_differential_from_extension R X H (N n) ON (GN n) GO B M
  F (tau M) a (DF a) ha (fun y hy hyB=>esym (hF y hy hyB)) (norm_class_one_differential hDF haB).
pose T := tau M a.
have [_ [W [hW [hRange _]]]] :=
  @allard_finite_tangent_projector_specification R n m M 2%N a (ltac:(by [])) hM ha.
have hRangeT v : Tan M a (T v) by rewrite hW; exact: hRange.
have [e [D [he [hD [_ [hDT _]]]]]] := @mk2_4_2_projector_differential_pairings R n m M a hM ha.
have hed : e = d := partial_function_single_valued he hd.
have hDFagree w (hw : Tan M a w) : DF a w = D w.
  have hew := hD w hw; rewrite hed in hew.
  exact ((hdE _ _).1 hew).2.
have hFSym u v : DF a (T u) (T v) = DF a (T v) (T u).
  by rewrite !hDFagree ?hRangeT // (hDT (T u) (T v) (hRangeT u) (hRangeT v)).2.
have hDecomp v : T v + (Id-T) v = v.
  by rewrite (linB (hom_eval_linear v)) hom_of_linearE /= addrC subrK.
have hExpand u v : DF a (T u) v = DF a (T u) (T v) + DF a (T u) ((Id-T) v).
  by rewrite -(linD (hom_linear (DF a (T u)))) hDecomp.
have hHSym u v : Hess u v = Hess v u.
  rewrite (hValues u v) (hValues v u) -/T (hExpand u v) (hExpand v u) (hFSym u v).
  exact: addrAC.
exists A,Dp,Hess,d; do 7 (split=> //).
move=> u hu; apply/(hdE _ _); split=> //.
apply: hom_ext=> v.
have hFix := height_projector_fixed hM ha hu.
have hN : (Id-T) u = 0 by rewrite (linB (hom_eval_linear u)) hom_of_linearE /= hFix subrr.
by rewrite (hValues u v) -/T hFix hN (lin0 (hom_linear (DF a (T v)))) addr0.
Qed.
End HeightNearestProjector.
