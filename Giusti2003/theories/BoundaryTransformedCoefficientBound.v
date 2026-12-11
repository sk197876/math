(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    For a constant form, composition with the inverse chart
    differential gives bounded Lipschitz coefficients on the patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  EuclideanHomInnerCharts EuclideanHomCompositionBound InnerNorm HilbertFormCompactness
  RealNormUP NormMetric Bilinear SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EllipticEnergyComparison.
From Giusti2003 Require Import BoundaryFlatteningForms.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTransformedCoefficientBound.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hK := (@euclidean_hom_inner_productP R m m).
Local Notation NH := (inner_norm hH).
Local Notation NK := (inner_norm hK).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => (`|z|)%R)).
Variable A : S_m H R^o 2.
Variable M : R.
Hypotheses (hM : 0 <= M) (hA : (op A <= M%:E)%E).
Local Notation f P := (@giusti_8_5_transformed_form R m k A P 1).
Local Notation valA := (elliptic_form_value A).
Local Notation bound := (2*M * m%:R).

Theorem giusti_8_5_transformed_constant_form_bound (P : Hom X X) (K : R) :
  0 <= K -> NK P <= K -> (op (f P) <= (M * m%:R*K^+2)%:E)%E.
Proof.
move=> hK0 hKP; apply/(symmetric_operator_norm_bound _ _ _).
move=> /tupleP [x t]; case/tupleP: t=> y t; rewrite (tuple0 t)=> ht.
change (is_true (`|elliptic_form_value (f P) x y| <= M * m%:R*K^+2)).
rewrite giusti_8_5_transformed_formE mul1r.
have hx : NH x <= 1 := ht ord0.
have hy : NH y <= 1 := ht ord_max.
have op0 z (hz : NH z <= 1) : NH (hom_comp z P) <= Num.sqrt m%:R*K.
  apply: le_trans (euclidean_composition_hilbert_bound z P) _.
  apply: (@ler_wpM2l R (Num.sqrt m%:R) (sqrtr_ge0 _) _ _).
  have h := @ler_pM R _ _ _ _ (inner_norm_nonnegative hH z) (inner_norm_nonnegative hK P) hz hKP.
  by rewrite mul1r in h.
have hVal := @elliptic_form_value_bound R H NH GH A M hA (hom_comp x P) (hom_comp y P).
apply: le_trans hVal _.
have hMul := @ler_pM R _ _ _ _ (inner_norm_nonnegative hH _) (inner_norm_nonnegative hH _)
  (op0 x hx) (op0 y hy).
have h := @ler_wpM2l R M hM _ _ hMul.
have e : M*((Num.sqrt m%:R*K)*(Num.sqrt m%:R*K)) = M * m%:R*K^+2.
  rewrite -expr2 exprMn sqr_sqrtr ?ler0n //; ring.
by rewrite -e -mulrA.
Qed.

Theorem giusti_8_5_transformed_constant_form_difference (P Q : Hom X X) (K : R) :
  0 <= K -> NK P <= K -> NK Q <= K ->
  (op (f P-f Q)%R <= (bound*K*NK (P-Q))%:E)%E.
Proof.
move=> hK0 hP hQ; apply/(symmetric_operator_norm_bound _ _ _).
move=> /tupleP [x t]; case/tupleP: t=> y t; rewrite (tuple0 t)=> ht.
change (is_true (`|elliptic_form_value (f P-f Q) x y| <= bound*K*NK (P-Q))).
rewrite elliptic_form_value_sub !giusti_8_5_transformed_formE !mul1r.
have hx : NH x <= 1 := ht ord0.
have hy : NH y <= 1 := ht ord_max.
have hSep z (hz : NH z <= 1) D c : NK D <= c -> NH (hom_comp z D) <= Num.sqrt m%:R * c.
  move=> hd; apply: le_trans (euclidean_composition_hilbert_bound z D) _.
  apply: (@ler_wpM2l R (Num.sqrt m%:R) (sqrtr_ge0 _) _ _).
  have h := @ler_pM R _ _ _ _ (inner_norm_nonnegative hH z) (inner_norm_nonnegative hK D) hz hd.
  by rewrite mul1r in h.
have e : valA (hom_comp x P) (hom_comp y P)-valA (hom_comp x Q) (hom_comp y Q) =
  valA (hom_comp x (P-Q)) (hom_comp y P)+valA (hom_comp x Q) (hom_comp y (P-Q)).
  rewrite !(linB (hom_postcompose_linear _)) (bilBl (elliptic_form_symmetric_bilinear A).1)
    (bilBr (elliptic_form_symmetric_bilinear A).1).
  ring.
rewrite e.
apply: le_trans (ler_normD _ _) _.
have hform v w := @elliptic_form_value_bound R H NH GH A M hA v w.
apply: le_trans (lerD (hform (hom_comp x (P-Q)) (hom_comp y P))
  (hform (hom_comp x Q) (hom_comp y (P-Q)))) _.
pose c := NK (P-Q).
have hLeft := @ler_pM R _ _ _ _ (inner_norm_nonnegative hH _) (inner_norm_nonnegative hH _)
  (hSep x hx (P-Q) c (lexx _)) (hSep y hy P K hP).
have hRight := @ler_pM R _ _ _ _ (inner_norm_nonnegative hH _) (inner_norm_nonnegative hH _)
  (hSep x hx Q K hQ) (hSep y hy (P-Q) c (lexx _)).
have h := lerD (@ler_wpM2l R M hM _ _ hLeft) (@ler_wpM2l R M hM _ _ hRight).
have eL : M*(NH (hom_comp x (P-Q))*NH (hom_comp y P))+
    M*(NH (hom_comp x Q)*NH (hom_comp y (P-Q))) =
    M*NH (hom_comp x (P-Q))*NH (hom_comp y P)+
    M*NH (hom_comp x Q)*NH (hom_comp y (P-Q)) by ring.
have eK : M*(Num.sqrt m%:R * c*(Num.sqrt m%:R*K))+M*(Num.sqrt m%:R*K*(Num.sqrt m%:R * c)) = bound*K * c.
  have eS : (Num.sqrt m%:R : R)^+2 = m%:R by rewrite sqr_sqrtr ?ler0n.
  have he : M*(Num.sqrt m%:R * c*(Num.sqrt m%:R*K))+M*(Num.sqrt m%:R*K*(Num.sqrt m%:R * c)) =
      2*M*(Num.sqrt m%:R)^+2*K * c by ring.
  by rewrite he eS.
by rewrite eL eK in h.
Qed.
End BoundaryTransformedCoefficientBound.
