(** MK2, Remark 3.7. Differentiate the retracted smoothings using
    the actual differential of the class-one retraction. *)
From mathcomp Require Import all_boot all_order all_algebra boolp lra ring
  classical_sets reals topology.
From Federer Require Import TensorUP Bilinear Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormClassOneUP NormDifferentialUP
  NormDifferentialScalar NormDifferentialChain NormOpenDomainLaws
  NormHigherCurveDerivativeUP NormedCurveDerivativeUP RetractionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntrinsicCurveRetractionDerivative.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (scalar_absolute_value_norm R).

(** Source for [mk2_intrinsic_curve_chain]: the derivative of
    the regularised curve composed with the retraction, MK2 3.7,
    by the actual chain rule of Federer 3.1.1(2). *)
Lemma mk2_intrinsic_curve_chain (A : set E) (f : E -> E) (C : R -> E) t v
    (L : Hom E E) :
  has_normed_curve_derivative N C t v -> has_norm_differential N N A f (C t) L ->
  has_normed_curve_derivative N (fun s => f (C s)) t (L v).
Proof.
move=> hC hL.
pose J := @scalar_coefficient_linear_map R E v.
have hOne : J 1 = v by change (1*:v = v); rewrite scale1r.
have hJ : has_norm_differential abs N setT C t J.
  apply/(@norm_differential_real_source R E N hN setT C t J).
  split; first exact: norm_full_domain_interior.
  by rewrite hOne.
have hD := @norm_differential_chain R R^o E E abs N N hAbs hN hN setT A C f
  t J L hJ hL.
have hCurve := ((@norm_differential_real_source R E N hN _ _ t _).1 hD).2.
by rewrite hom_compE hOne in hCurve.
Qed.

(** Source for [mk2_intrinsic_curve_retraction_fixes_velocity]:
    the retraction of Federer 3.1.20 fixes the original curve
    in MK2 3.7, and its actual differential fixes the velocity. *)
Lemma mk2_intrinsic_curve_retraction_fixes_velocity (A M : set E) (f : E -> E)
    (C : R -> E) t v (L : Hom E E) :
  is_norm_class_retraction hN A M f 1 -> (forall s, M (C s)) ->
  has_normed_curve_derivative N C t v -> has_norm_differential N N A f (C t) L -> L v = v.
Proof.
move=> hf hM hC hL.
have hIdent : (fun s => f (C s)) = C.
  apply: funext=> s; exact: (norm_retraction_fixed hf (hM s)).
have hD := mk2_intrinsic_curve_chain hC hL.
rewrite hIdent in hD.
exact (@punctured_norm_limit_unique R E N hN
  (fun s => s^-1*:(C (t+s)-C t)) (L v) v hD hC).
Qed.

(** Source for [mk2_intrinsic_curve_field_limit_bound]: the joint
    continuity of the class-one differential applied to the
    approximating velocity in MK2 3.7, using the operator bounds
    from Federer 3.1.1 and 3.1.11. *)
Lemma mk2_intrinsic_curve_field_limit_bound (A : set E) (f : E -> E)
    (D : E -> Hom E E) (x v : E) eta :
  is_norm_class_one_field N N A f D -> A x -> 0 < eta ->
  exists d : R, 0 < d /\ forall y w, A y -> N (y-x) < d -> N (w-v) < d ->
    N (D y w-D x v) < eta.
Proof.
move=> hD hx hEta.
have [B [hB hBnd]] := norm_differential_bounded (norm_class_one_differential hD hx).
pose K := N v+1.
have hK : 0 < K := ltr_wpDl (inner_norm_nonnegative hP v) ltr01.
have hBp : 0 < 2*(B+1) by nra.
have hKp : 0 < 2*K by nra.
have hEtaK : 0 < eta/(2*K) by rewrite divr_gt0.
have [r [hr hContinuity]] := norm_class_one_continuity hD hx hEtaK.
pose d := Num.min r (Num.min 1 (eta/(2*(B+1)))).
exists d; split; first by rewrite /d !lt_min hr ltr01 divr_gt0.
move=> y w hy.
rewrite /d lt_min => /andP [hNear _].
rewrite /d !lt_min => /andP [_ /andP [hClose hCloseB]].
have hEq : x+(y-x)=y by rewrite addrC subrK.
have hMove := hContinuity (y-x) (ltac:(by rewrite hEq)) hNear w.
rewrite hEq in hMove.
have hSub : (D y-D x) w = D y w-D x w.
  have hNeg : -D x = (-1)*:D x by rewrite scaleN1r.
  by rewrite hNeg hom_addE hom_scaleE scaleN1r.
rewrite hSub in hMove.
have hSize : N w <= K.
  have he : w = (w-v)+v by rewrite subrK.
  rewrite {1}he /K [N v+1]addrC.
  exact: le_trans (inner_norm_triangle _ _ _) (lerD (ltW hClose) (lexx _)).
have hSmallMove : N (D y w-D x w) <= eta/2.
  apply: le_trans hMove _.
  have hh := ler_wpM2l (ltW hEtaK) hSize.
  have he : eta/(2*K)*K=eta/2 by field; rewrite (gt_eqF hK).
  by rewrite he in hh.
have hSmallApply : N (D x (w-v)) < eta/2.
  have hWide : B <= B+1 by rewrite lerDl ler01.
  apply: le_lt_trans (hBnd (w-v)) _.
  apply: le_lt_trans (ler_wpM2r (inner_norm_nonnegative hP _) hWide) _.
  have hB1 : 0 < B+1 by lra.
  have hh : (B+1)*N (w-v) < (B+1)*(eta/(2*(B+1)))
    by rewrite ltr_pM2l.
  have he : (B+1)*(eta/(2*(B+1)))=eta/2 by field; rewrite (gt_eqF hB1).
  by rewrite he in hh.
have he : D y w-D x v = (D y w-D x w)+D x (w-v).
  by rewrite (linB (hom_linear (D x))) addrA subrK.
rewrite he; apply: le_lt_trans (inner_norm_triangle _ _ _) _.
have he2 : eta/2+eta/2=eta by lra.
rewrite -he2; exact (ler_ltD hSmallMove hSmallApply).
Qed.
End IntrinsicCurveRetractionDerivative.
