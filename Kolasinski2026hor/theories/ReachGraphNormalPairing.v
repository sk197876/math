(** MK2, Corollary 3.17. Pairing the second fundamental form
    against a normal vector keeps exactly the last block of
    the second differential of the graph inclusion. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  NormDifferentialUP NormDifferentialLocal NormDifferentialDirectional NormDifferentialLinear NormDifferentialArithmetic
  NormDifferentialChain NormDifferentialBilinearProduct ProductInnerDifferential
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomSpaceTopology EuclideanBlockNorms EuclideanBlockLinearMaps
  NormLinearIsometryInverse EuclideanSubmanifoldUP TangentConeUP NormalConeUP.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteSecondFundamentalFormUnique.
From MK2 Require Import ReachGraphCharts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphNormalPairing.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation X := (R_n R (m+q)).
Local Notation H := (Hom V W).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation P := (@euclidean_inner_product R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation NX := (inner_norm hX).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GW := (inner_norm_real_norm hW).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation ON := (@euclidean_operator_norm R m q).
Local Notation GO := (@euclidean_operator_norm_is_norm R m q).
Local Notation j := (@euclidean_first_injection_map R m q).
Local Notation e := (@euclidean_last_injection_map R m q).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation Diota := (@mk2_graph_differential R m q).
Local Notation Tan M x := (norm_tangent_cone NX M x).
Local Notation Nor M x := (inner_normal_cone NX P M x).
Local Notation form := (@is_local_second_fundamental_form R (m+q)).

Lemma mk2_graph_tangent_field_differential (A : set V) (D : V -> H) x
    (K : Hom V H) (u : V) :
  has_norm_differential NV ON A D x K ->
  exists L : Hom V X,
    has_norm_differential NV NX A (fun y=>Diota (D y) u) x L /\
    forall w, L w=e (K w u).
Proof.
move=> hK.
pose J := @HomMap R H W (fun F=>F u) (introT (asboolP _) (hom_eval_linear u)).
have hJ z : J z=z u by [].
have hBound : norm_bounded_linear ON NW J.
  exists (NV u); split; first exact: inner_norm_nonnegative.
  move=> z; rewrite hJ.
  have he := @hom_operator_norm_bound R V W _ _ hV hW m _ (@coordinate_basisP R m) z u.
  by rewrite mulrC in he.
have hEval := @norm_differential_postcompose_linear R V H W NV ON NW GV GO GW
  A D x K J hBound hK.
have hE := @norm_linear_isometry_bounded R W X NW NX e (@euclidean_last_injection_norm R m q).
have hLast := @norm_differential_postcompose_linear R V W X NV NW NX GV GW GX
  A (fun y=>J (D y)) x (hom_comp J K) e hE hEval.
have hConst := @norm_differential_constant R V X NV NX GV GX A x (j u)
  (norm_differential_interior hK).
have hSum := norm_differential_add GX hConst hLast.
have hEq : (fun y=>j u+e (J (D y))) = (fun y=>Diota (D y) u).
  apply: funext=> y; by rewrite /mk2_graph_differential hom_addE hom_compE hJ.
rewrite add0r hEq in hSum.
exists (hom_comp e (hom_comp J K)); split; first exact hSum.
by move=> w; rewrite !hom_compE hJ.
Qed.

(** The printed projection formula is identified by its scalar
    pairings with the actual normal space. *)
Lemma mk2_graph_second_fundamental_normal_pairing (A : set V) (f : V -> W)
    (D : V -> H) (x : V) (K : Hom V H) (b : X -> X -> X) (u w : V) (d : X) :
  let M := Iota f @` A in
  @is_euclidean_submanifold R (m+q) m 2 M -> A x ->
  (forall z, A z -> has_norm_differential NV NW A f z (D z)) ->
  has_norm_differential NV ON A D x K -> form M (Iota f x) b -> Nor M (Iota f x) d ->
  P (b (Diota (D x) u) (Diota (D x) w)) d = P (e (K w u)) d.
Proof.
move=> M hM hx hD hK hb hd.
have hMx : M (Iota f x) by exists x.
have [U [G [L [hGx [hG hNormal]]]]] :=
  @allard_2_5_1_finite_normal_field_value R (m+q) m M (Iota f x) d hM hMx hd.
have hTan z (hz : A z) v : Tan M (Iota f z) (Diota (D z) v).
  rewrite (@mk2_graph_tangent R m q A f z (D z) (hD z hz)).
  by exists v.
have [L0 [hField hFieldE]] := @mk2_graph_tangent_field_differential A D x K u hK.
have hComp := norm_differential_chain GV GX GX (mk2_graph_has_differential (hD x hx)) hG.
pose E := fun y => A y /\ U (Iota f y).
have hRestricted := norm_differential_restrict (fun y (hy : E y)=>hy.1)
  (norm_differential_interior hComp) hField.
have hBound v z : `|P v z| <= 1 * (NX v * NX z).
  by rewrite mul1r; exact: inner_cauchy hX v z.
have hPair := @norm_differential_bilinear_product R V X X R^o NV NX NX
  (fun t:R^o=>`|t|) GV GX GX (scalar_absolute_value_norm R) P (inner_bilinear hX) 1
  E (fun y=>Diota (D y) u) (fun y=>G (Iota f y)) x L0 (hom_comp L (Diota (D x)))
  ler01 hBound hRestricted hComp.
have hZero z (hz : E z) : P (Diota (D z) u) (G (Iota f z))=0.
  apply: hNormal.
  - exists z; first exact hz.1.
    by [].
  - exact hz.2.
  - exact: hTan z hz.1 u.
have hDiffZero := @norm_differential_domain_agreement R V R^o NV (fun t:R^o=>`|t|)
  GV E _ (fun _=>0) x _ hZero hPair.
have hConst := @norm_differential_constant R V R^o NV (fun t:R^o=>`|t|) GV
  (scalar_absolute_value_norm R) E x 0 (norm_differential_interior hPair).
have he := norm_differential_unique GV (scalar_absolute_value_norm R) hDiffZero hConst.
have hw := congr1 (fun F : Hom V R^o=>F w) he.
change (P (L0 w) (G (Iota f x)) + P (Diota (D x) u) (L (Diota (D x) w))=0) in hw.
case: hb=> _ _ _ hAllardTest.
have hAllard := hAllardTest U G L (Diota (D x) u) (Diota (D x) w)
  hNormal hG (hTan x hx u) (hTan x hx w).
rewrite hAllard hGx hFieldE in hw.
apply/eqP; move/eqP: hw.
by rewrite subr_eq0 eq_sym.
Qed.
End ReachGraphNormalPairing.
