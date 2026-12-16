(** MK2, Lemma 5.3. Compute the second differential of the
    squared normal residual along a line in the original coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra ring.
From Federer Require Import TensorUP Hom Bilinear InnerProductUP InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP NormDifferentialUP NormDifferentialScalar NormDifferentialLinear
  NormDifferentialArithmetic NormDifferentialSubtraction NormDifferentialDirectional
  NormDifferentialBilinearProduct NormBilinearDifferentialAlgebra NormOpenDomainLaws
  NormedCurveDerivativeUP RealCurveDerivativeUP RealCurveDerivativeLaws RealCurveDerivativeAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Lemma mk2_differential_along_line (R : realType) (X Y : lmodType R)
    (NX : X -> R) (NY : Y -> R) (hNX : is_real_norm NX) (hNY : is_real_norm NY)
    (U : set X) (F : X -> Y) (D : Hom X Y) (a u : X) (t : R) :
  has_norm_differential NX NY U F (a+t*:u) D ->
  has_normed_curve_derivative NY (fun s=>F (a+s*:u)) t (D u).
Proof.
move=> hD e he.
have [r [hr hR]] := norm_differential_directional_limit hNX hNY hD u he.
exists r; split=> // h hh.
by rewrite scalerDl addrA; exact: hR h hh.
Qed.

Section SquaredDistanceCurveJet.
Variable R : realType.
Variable X : lmodType R.
Variable P : X -> X -> R.
Hypothesis hP : is_inner_product P.
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation NR := (fun z : R^o=>`|z|).
Local Notation hNR := (@scalar_absolute_value_norm R).

Lemma mk2_squared_residual_curve_jet (f d : R -> X) (a : X) (t : R) (v : X) :
  has_normed_curve_derivative N f t (d t) -> has_normed_curve_derivative N d t v ->
  has_real_curve_derivative (fun s=>N (a-f s)^+2) t (-2*P (a-f t) (d t)) /\
  has_real_curve_derivative (fun s=>-2*P (a-f s) (d s)) t
    (2*N (d t)^+2-2*P (a-f t) v).
Proof.
move=> hf hd.
have hlin (w : X) : linear (fun z : R^o=>z*:w).
  by move=> c z s; rewrite /= scalerDl scalerA.
pose J w := @HomMap R R^o X (fun z=>z*:w) (introT (asboolP _) (hlin w)).
have hJ w : J w 1 = w by change (1*:w=w); rewrite scale1r.
have hFull := norm_full_domain_interior NR t.
have hF : has_norm_differential NR N setT f t (J (d t)).
  apply/(norm_differential_real_source hN); by rewrite hJ.
have hD : has_norm_differential NR N setT d t (J v).
  apply/(norm_differential_real_source hN); by rewrite hJ.
have hConstant := @norm_differential_constant R R^o X NR N hNR hN setT t a hFull.
have hResidual := norm_differential_subtract hNR hN hConstant hF.
pose A := (0-J (d t) : Hom R^o X).
have hA : A 1 = -d t by rewrite /A (linB (hom_eval_linear _)) hom_zeroE hJ sub0r.
have hBound x y : NR (P x y)<=1*(N x*N y) by rewrite mul1r; exact: inner_cauchy hP x y.
have hProd (g h : R -> X) (G H : Hom R^o X) :=
  @norm_differential_bilinear_product R R^o X X R^o NR N N NR hNR hN hN hNR
    P (inner_bilinear hP) 1 setT g h t G H ler01 hBound.
have hSquare := hProd (fun s=>a-f s) (fun s=>a-f s) A A hResidual hResidual.
have hMixed := hProd (fun s=>a-f s) d A (J v) hResidual hD.
have hScaled := @norm_differential_scale R R^o R^o NR NR hNR hNR setT _ t _ (-2) hMixed.
have hTerm x y G H :
    (@norm_bilinear_product_linear_term R R^o X X R^o P (inner_bilinear hP) x y G H) 1 =
    P (G 1) y+P x (H 1) by [].
pose B := norm_bilinear_product_linear_term (inner_bilinear hP) (a-f t) (a-f t) A A.
pose M := norm_bilinear_product_linear_term (inner_bilinear hP) (a-f t) (d t) A (J v).
have hSquareD := (@norm_differential_real_source R R^o NR hNR setT _ t B).1 hSquare.
have hScaledD := (@norm_differential_real_source R R^o NR hNR setT _ t ((-2)*:M)).1 hScaled.
have hB : B 1 = -2*P (a-f t) (d t).
  rewrite /B hTerm hA -[(-d t)]scaleN1r (bilZl (inner_bilinear hP))
    (bilZr (inner_bilinear hP)) (inner_symmetric hP (d t) (a-f t)).
  change (-1*P (a-f t) (d t)+ -1*P (a-f t) (d t) = -2*P (a-f t) (d t)); ring.
have hM : ((-2)*:M) 1 = 2*N (d t)^+2-2*P (a-f t) v.
  rewrite hom_scaleE /M hTerm hA hJ -[(-d t)]scaleN1r (bilZl (inner_bilinear hP)) inner_norm_sqr.
  change (-2*((-1)*P (d t) (d t)+P (a-f t) v) = 2*P (d t) (d t)-2*P (a-f t) v); ring.
have hScalar (g : R -> R) (b : R) :
    has_normed_curve_derivative NR g t b -> has_real_curve_derivative g t b.
  move=> hg eps he.
  have [r [hr hR]] := hg eps he.
  exists r; split=> // z hz.
  have hs := hR z hz.
  change (is_true (`|z^-1*(g (t+z)-g t)-b|<eps)) in hs.
  by rewrite mulrC in hs.
split.
- have he : (fun s=>N (a-f s)^+2) = (fun s=>P (a-f s) (a-f s)) by apply: funext=> s; rewrite inner_norm_sqr.
  rewrite he -hB.
  exact: hScalar hSquareD.2.
- rewrite -hM.
  exact: hScalar hScaledD.2.
Qed.
End SquaredDistanceCurveJet.

Lemma mk2_curve_derivative_add (R : realType) (f g : R -> R) (t a b : R) :
  has_real_curve_derivative f t a -> has_real_curve_derivative g t b ->
  has_real_curve_derivative (fun s=>f s+g s) t (a+b).
Proof.
move=> hf hg.
have h := has_real_curve_derivative_subtract hf (real_curve_derivative_scale (-1) hg).
have he : (fun s=>f s-(-1)*g s) = (fun s=>f s+g s) by apply: funext=> s; ring.
by rewrite he mulN1r opprK in h.
Qed.
