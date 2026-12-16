(** MK2, Remark 5.2. Differentiate the pairing of the chart's
    tangent field with an Allard normal field at the origin. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology NormDifferentialUP
  NormDifferentialChain NormDifferentialLinear ProductInnerDifferential NormDifferentialLocal NormDifferentialBilinearProduct
  NormBilinearDifferentialAlgebra NormDifferentialDirectional NormOpenDomainLaws
  NormFiniteLinearBound EuclideanSubmanifoldUP TangentConeUP NormalConeUP AdjointUP.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteSecondFundamentalFormUnique.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegraphSecondFundamental.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation P := (@euclidean_inner_product R n).
Local Notation B := (@euclidean_inner_product R m).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation J := (Hom Y X).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation hNY := (inner_norm_real_norm hB).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation hOJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation Tan M z := (norm_tangent_cone N M z).
Local Notation Nor M z := (inner_normal_cone N P M z).

Lemma mk2_5_2_tangent_graph_form_at_origin (M : set X) (V : set Y) (g : Y -> X)
    (D : Y -> J) (K : Hom Y J) (j : J) (q : Hom X Y) (b : X -> X -> X) :
  @is_euclidean_submanifold R n m 2 M -> V 0 -> g 0 = 0 -> D 0 = j ->
  is_adjoint B P (hom_as_linear j) (hom_as_linear q) ->
  (forall z, V z -> M (g z)) ->
  (forall z, V z -> Tan M (g z) = range (D z)) ->
  (forall z, V z -> cancel (D z) q) ->
  has_norm_differential NY N V g 0 (D 0) ->
  has_norm_differential NY OJ V D 0 K ->
  is_local_second_fundamental_form M 0 b ->
  forall u v, b (j u) (j v) = K v u.
Proof.
move=> hM hV hg hDj hAdj hMap hTan hQ hD hK hb u v.
have h0M : M 0 by rewrite -hg; exact: hMap.
have hT0 w : Tan M 0 w = range j w.
  by rewrite -{1}hg (hTan _ hV) hDj.
have hT w : Tan M 0 (j w) by rewrite hT0; exists w.
pose E := @HomMap R J X (fun L=>L u) (introT (asboolP _) (hom_eval_linear u)).
have hE : norm_bounded_linear OJ N E.
  exists (NY u); split; first exact: inner_norm_nonnegative.
  move=> L; change (N (L u)<=NY u*OJ L); rewrite mulrC.
  exact: (@hom_operator_norm_bound R Y X _ _ hB hP m _ (@coordinate_basisP R m) L u).
have hTangent := @norm_differential_postcompose_linear R Y J X NY OJ N hNY hOJ NX
  V D 0 K E hE hK.
have hEv w : hom_comp E K w = K w u by rewrite hom_compE.
pose Q := hom_comp q E.
have hq := @norm_finite_linear_bounded R X Y N NY NX hNY n _ (@coordinate_basisP R n) q.
have hQB : norm_bounded_linear OJ NY Q.
  have [c [hc hCQ]] := hq.
  have [d [hd hDE]] := hE.
  exists (c*d); split; first exact: mulr_ge0 hc hd.
  move=> L; change (NY (q (E L))<=c*d*OJ L).
  rewrite -mulrA; exact: le_trans (hCQ _) (ler_wpM2l hc (hDE L)).
have hC := @norm_differential_postcompose_linear R Y J Y NY OJ NY hNY hOJ hNY
  V D 0 K Q hQB hK.
have hConstant : has_norm_differential NY NY V (fun _=>u) 0 0 :=
  @norm_differential_constant R Y Y NY NY hNY hNY V 0 u (norm_differential_interior hK).
have hQAt : has_norm_differential NY NY V (fun _=>u) 0 (hom_comp Q K).
  apply: (norm_differential_domain_agreement hNY _ hC)=> z hz.
  exact: (hQ z hz u).
have hQZero := norm_differential_unique hNY hNY hQAt hConstant.
have hKv : q (K v u) = 0.
  have he := congr1 (fun L : Hom Y Y=>L v) hQZero.
  by rewrite hom_compE hom_zeroE in he.
pose c := K v u-b (j u) (j v).
have hTc w : P (j w) c = 0.
  have [_ _ hBnormal _] := hb.
  rewrite /c (bilBr (inner_bilinear hP)) (hBnormal _ _ _ (hT u) (hT v) (hT w)) subr0.
  change (P ((hom_as_linear j) w) (K v u) = 0).
  rewrite -hAdj; change (B w (q (K v u)) = 0).
  by rewrite hKv (bil0r (inner_bilinear hB)).
have hNc : Nor M 0 c.
  move=> w; rewrite hT0; move=> [a _ <-].
  by rewrite (inner_symmetric hP) hTc.
have [W [G [L [hG0 [hG hNormal]]]]] :=
  @allard_2_5_1_finite_normal_field_value R n m M 0 c hM h0M hNc.
have hG' : has_norm_differential N N W G (g 0) L by rewrite hg.
have hComp := norm_differential_chain hNY NX NX hD hG'.
pose A := fun y => V y /\ W (g y).
have hRestricted := norm_differential_restrict (fun y (hy : A y)=>hy.1)
  (norm_differential_interior hComp) hTangent.
have hBound a z : `|P a z| <= 1 * (N a * N z).
  by rewrite mul1r; exact: inner_cauchy hP a z.
have hPair := @norm_differential_bilinear_product R Y X X R^o NY N N
  (fun t:R^o=>`|t|) hNY NX NX (scalar_absolute_value_norm R) P (inner_bilinear hP) 1
  A (fun y=>D y u) (fun y=>G (g y)) 0 (hom_comp E K) (hom_comp L (D 0))
  ler01 hBound hRestricted hComp.
have hZero z (hz : A z) : P (D z u) (G (g z)) = 0.
  apply: hNormal.
  - exact: hMap z hz.1.
  - exact hz.2.
  - by rewrite (hTan _ hz.1); exists u.
have hDiffZero := @norm_differential_domain_agreement R Y R^o NY (fun t:R^o=>`|t|)
  hNY A _ (fun _=>0) 0 _ hZero hPair.
have hConst := @norm_differential_constant R Y R^o NY (fun t:R^o=>`|t|) hNY
  (scalar_absolute_value_norm R) A 0 0 (norm_differential_interior hPair).
have he := norm_differential_unique hNY (scalar_absolute_value_norm R) hDiffZero hConst.
have hw := congr1 (fun F : Hom Y R^o=>F v) he.
change (P (hom_comp E K v) (G (g 0)) + P (D 0 u) (L (D 0 v)) = 0) in hw.
case: hb=> _ _ _ hTest.
have hAllard := hTest W G L (j u) (j v) hNormal hG (hT u) (hT v).
rewrite hEv hg hDj hAllard hG0 in hw.
have hcc : N c ^+2 = 0.
  rewrite inner_norm_sqr.
  change (P (K v u-b (j u) (j v)) c = 0).
  rewrite (bilBl (inner_bilinear hP)).
  exact hw.
have hc : c = 0 by apply/eqP; move/eqP: hcc; rewrite expf_eq0 inner_norm_eq0.
by apply/eqP; move/eqP: hc; rewrite /c subr_eq0 eq_sym.
Qed.
End RegraphSecondFundamental.
