(** Giusti (2003), section 8.5 and Theorem 10.3. An orthogonal
    coordinate change preserves the Hilbert norm of the gradient,
    the coefficient norm bound and the Legendre constant. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanHomCompositionBound EuclideanOrthogonalAdjointInverse EuclideanRectangularAdjoint
  OrthogonalMaps Hom HomOrthogonalChange GammaNaturality TensorUP FiniteCoordinates InnerNorm
  HilbertFormCompactness RealNormUP NormMetric SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EuclideanRankOneInner.
From Giusti2003 Require Import BoundaryFlatteningForms.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryOrthogonalForm.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotX := (@euclidean_inner_product R m).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation op := (symmetric_operator_norm GH.1 NS).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Variable Q : Hom X X.
Hypothesis hQ : is_orthogonal_map dotX dotX (hom_as_linear Q).

Lemma giusti_10_3_orthogonal_gradient_norm (F : H) :
  NH (hom_comp F Q) = NH F.
Proof.
have hId := @orthogonal_identity R Y dotY.
have h := @hom_norm_orthogonal_change R X Y dotX dotY hX hY m
  (@coordinate_basis R m) (@coordinate_basisP R m) (hom_as_linear Q) (linear_id Y) hQ hId F.
have e0 : Hom_sandwich (hom_as_linear Q) (linear_id Y) F = hom_comp F Q.
  by apply: hom_ext=> x; rewrite Hom_sandwichE hom_compE.
by rewrite !euclidean_hilbert_hom_normE -e0.
Qed.

Variable A : S_m H R^o 2.
Local Notation A_Q := (@giusti_8_5_transformed_form R m k A Q 1).

Theorem giusti_10_3_orthogonal_coefficient_bound M :
  0 <= M -> (op A <= M%:E)%E -> (op A_Q <= M%:E)%E.
Proof.
move=> hM hA.
apply: (@symmetric_operator_norm_bound R H R^o NH GH.1 NS 2 A_Q M).2.
move=> /tupleP [v t]; case/tupleP: t=> w t; rewrite (tuple0 t)=> ht.
change (is_true (NS (elliptic_form_value A_Q v w) <= M)).
have hV : NH v <= 1 := ht ord0.
have hW : NH w <= 1 := ht ord_max.
rewrite giusti_8_5_transformed_formE mul1r.
apply: le_trans (@elliptic_form_value_bound R H NH GH A M hA _ _) _.
rewrite !giusti_10_3_orthogonal_gradient_norm.
have hMv := @ler_wpM2l R M hM _ _ hV.
apply: le_trans (@ler_wpM2r R (NH w) (inner_norm_nonnegative hH w) _ _ hMv) _.
by rewrite mulr1; move: (@ler_wpM2l R M hM _ _ hW); rewrite mulr1.
Qed.

Theorem giusti_10_3_orthogonal_legendre_bound c :
  0 <= c ->
  (forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)) ->
  forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A_Q (rank v w) (rank v w).
Proof.
move=> hc hA v w.
have hOrtho := @euclidean_orthogonal_adjoint_orthogonal R m Q hQ.
have hN := @orthogonal_map_norm R X X dotX dotX hX hX
  (hom_as_linear (euclidean_rectangular_adjoint Q)) hOrtho.
have hLower x : 1*NX x <= NX (euclidean_rectangular_adjoint Q x).
  rewrite mul1r.
  change (is_true (NX x <= NX (hom_as_linear (euclidean_rectangular_adjoint Q) x))).
  by rewrite hN.
have h := @giusti_8_5_transformed_legendre R m k A Q 1 c 1 ler01 hc ler01 hLower hA v w.
by rewrite mul1r expr1n mulr1 in h.
Qed.
End BoundaryOrthogonalForm.
