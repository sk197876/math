(** MK2, Lemma 4.4 and Lemma 4.7. For a normal displacement
    the evaluation of the relative projector derivative is the
    symmetric shape operator used in Lemma 3.2. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  EuclideanHomOperator FiniteCoordinates HomSpaceTopology NormDifferentialUP
  NormOperatorNorm NormOperatorNormUP EuclideanSubmanifoldUP TangentConeUP NormalConeUP
  GrassmannSubspaces ModuleQuotient SubspaceCarrier GrassmannHomogeneousSpace PartialFunctionUP.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector.
From KolasinskiMenne2017 Require Import SecondFundamentalFormProjector SecondFormNorm.
From MK2 Require Import ShapeOperatorContraction NormalFrameShapeDerivative HeightCurvatureBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightShapeOperator.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation GN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation Tan M z := (norm_tangent_cone N M z).
Local Notation Nor M z := (inner_normal_cone N P M z).
Local Notation dtau := (@mk2_height_tangent_projector_differential R n m).

Lemma mk2_height_normal_shape_operator (M : set X) (x v : X) (B : X -> X -> X) :
  @is_euclidean_submanifold R n m 2 M -> M x -> Nor M x v ->
  @is_local_second_fundamental_form R n M x B ->
  exists (d : partial_function X H) (D : Hom X H) (Q : H),
    partial_function_graph (dtau M) x d /\
    (forall u, partial_function_graph d (tau M x u) (D u)) /\
    (forall u, Q u = D u v) /\
    (forall u, Tan M x (Q u)) /\
    (forall u w, P (Q u) w = P (B (tau M x u) (tau M x w)) v) /\
    ((ON Q)%:E <= mk2_second_fundamental_form_norm (Tan M x) B * (N v)%:E)%E.
Proof.
move=> hM hx hv hB.
have [d [D [hD [hd [hDval [_ [hPair hNorm]]]]]]] :=
  @kolasinski_menne_2017_3_1 R n m M x B hM hx hB.
pose p := tau M x.
pose J := @HomMap R H X (fun A : H=>A v) (introT (asboolP _) (@hom_eval_linear R X X v)).
pose Q := hom_comp J D.
have hQ u : Q u = D u v by rewrite /Q hom_compE.
have [_ [W [hW [hWmem hPerp]]]] :=
  @allard_finite_tangent_projector_specification R n m M 2%N x (ltac:(by [])) hM hx.
have hZero : Tan M x 0 by rewrite hW; exact: subspace_zero.
have hT w : Tan M x (p w) by rewrite hW; exact: hWmem.
have hN w : Nor M x (w-p w).
  apply/(@mk2_submanifold_normal_pairing R n m M x _ hM hx)=> t ht.
  rewrite (inner_symmetric hP); apply: hPerp.
  by rewrite -hW.
have hpN w (hw : Nor M x w) : p w = 0.
  apply: (@grassmann_perpendicular_member_zero R X P hP m W _ (hWmem w))=> t ht.
  have he := @hPerp w t ht.
  have hw0 := (@mk2_submanifold_normal_pairing R n m M x w hM hx).1 hw t (ltac:(by rewrite hW)).
  apply/eqP; move/eqP: he; by rewrite (bilBl (inner_bilinear hP)) (inner_symmetric hP w t) hw0 sub0r oppr_eq0.
have hB0 r (hr : Tan M x r) : B r 0 = 0.
  have [hSym hBlin _ _] := hB.
  have he := hBlin 1 0 0 r hZero hZero hr.
  rewrite scaler0 add0r scale1r in he.
  have he0 := congr1 (fun w : X => w-B 0 r) he.
  rewrite subrr addrK in he0.
  by rewrite (hSym r 0 hr hZero) -he0.
have hSample u w : P (Q u) w = P (B (p u) (p w)) v.
  by rewrite hQ hPair (hpN v hv) (hB0 _ (hT u)) (bil0l (inner_bilinear hP)) add0r.
have hIm u : Tan M x (Q u).
  have h := hSample u (Q u-p (Q u)).
  rewrite (hpN _ (hN (Q u))) (hB0 _ (hT u)) (bil0l (inner_bilinear hP)) in h.
  have h' := @hPerp (Q u) (p (Q u)) (hWmem (Q u)).
  have hz : P (Q u-p (Q u)) (Q u-p (Q u)) = 0.
    by rewrite (bilBr (inner_bilinear hP)) (inner_symmetric hP (Q u-p (Q u)) (Q u)) h h' subrr.
  have he : Q u-p (Q u) = 0 by apply/eqP; rewrite -(inner_self_eq0 hP) hz.
  have hE : Q u = p (Q u) by apply/eqP; move/eqP: he; rewrite subr_eq0.
  by rewrite hE; exact: hT.
exists d,D,Q; do 5 (split=> //).
pose c := norm_operator_norm GN GO hD.
have hc := norm_operator_norm_specification GN GO hD.
change ((ON Q)%:E <= km_3_1_second_form_norm (Tan M x) B * (N v)%:E)%E.
rewrite hNorm -EFinM lee_fin.
apply: (@hom_operator_norm_least R X X P P hP hP n (@coordinate_basis R n) (@coordinate_basisP R n) Q).
- exact: mulr_ge0 (norm_operator_nonnegative hc) (inner_norm_nonnegative hP v).
- move=> u; rewrite hQ.
  have hApp := @hom_operator_norm_bound R X X P P hP hP n
    (@coordinate_basis R n) (@coordinate_basisP R n) (D u) v.
  apply: le_trans hApp _.
  change (is_true (ON (D u)*N v <= (c*N v)*N u)).
  rewrite (mulrAC c (N v) (N u)).
  exact (ler_wpM2r (inner_norm_nonnegative hP v) (norm_operator_bound hc u)).
Qed.
End HeightShapeOperator.
