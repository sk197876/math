(** MK2, Remark 4.5. The inverse of the tangent restriction,
    composed with the shape operator, is the series of
    its strictly positive powers. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities RealNormUP EuclideanHomOperator EuclideanEndomorphismAlgebra
  NormMetric NormDifferentialUP NormBoundedLinearTopology NormAlgebraNeumann
  AlgebraUP AlgebraPowers AlgebraGeometricSum ModuleQuotient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightNeumannSeries.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation A := (@euclidean_endomorphism_algebra R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation O := (real_norm_metric_space GO).
Local Notation mul := (alg_mul A).
Local Notation Id := (alg_one A).

Lemma mk2_height_beta_inverse_neumann (T : subspace X) (p g inv : H) :
  (forall v, T v -> p v = v) -> (forall v, T (g v)) ->
  (forall v, T v -> inv ((p-g) v) = v) -> ON g<1 ->
  (fun k : nat => (\sum_(i < k) @algebra_power R A g i.+1 : O)) @ \oo -->
    (hom_comp inv g : O).
Proof.
move=> hp hg hInv hSmall.
have hMul := @euclidean_endomorphism_norm_product R n.
have [y [hY [hLeft _]]] := @norm_algebra_neumann_series R A ON GO hMul
  (@euclidean_endomorphism_algebra_complete R n) g hSmall.
pose Rg := @HomMap R A A (fun v=>mul v g) (introT (asboolP _) ((alg_bilinear A).1 g)).
have hRg : norm_bounded_linear ON ON Rg.
  exists (ON g); split.
  - exact (real_seminorm_nonnegative GO.1 g).
  - move=> v; rewrite mulrC; exact: hMul.
have hC := @norm_bounded_linear_continuous R A A ON ON GO GO Rg hRg.
have hV : (fun k => (Rg (@algebra_geometric_sum R A g k) : O)) @ \oo --> (Rg y : O).
  move=> V hV; exact: hY _ (hC y V hV).
have hS k : Rg (@algebra_geometric_sum R A g k) = \sum_(i<k) @algebra_power R A g i.+1.
  rewrite /algebra_geometric_sum -[LHS]hom_as_linearE linear_sum.
  apply: eq_bigr=> i _; exact: algebra_power_multiply_right.
have hEnd : Rg y = hom_comp inv g.
  apply: hom_ext=> v.
  pose w := y (g v).
  have h := congr1 (fun F : H=>F (g v)) hLeft.
  change ((Id-g) w = g v) in h.
  rewrite (linB (hom_eval_linear w)) hom_of_linearE /= in h.
  have hW : w = g v+g w.
    have h' := congr1 (fun t : X=>t+g w) h.
    change (w-g w+g w = g v+g w) in h'.
    by rewrite subrK in h'.
  have hw : T w by rewrite hW; exact: subspace_add (hg v) (hg w).
  have hP' : (p-g) w = g v.
    by rewrite (linB (hom_eval_linear w)) (hp w hw).
  have hE := hInv w hw.
  change (w = inv (g v)).
  by rewrite -hP' hE.
have he : (fun k => (Rg (@algebra_geometric_sum R A g k) : O)) =
    (fun k => (\sum_(i<k) @algebra_power R A g i.+1 : O)) by apply: funext.
by rewrite he hEnd in hV.
Qed.
End HeightNeumannSeries.
