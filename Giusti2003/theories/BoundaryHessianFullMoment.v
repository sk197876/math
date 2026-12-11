(** Giusti (2003), equations (10.11)–(10.12). The tangential
    and mixed part and the normal-normal part together give the
    full quadratic moment of the Hessian. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerProductUP
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness TotalScalarLpUP TotalScalarLpFiniteSeminorm
  SummableRealFunctionUP.
From Giusti2003 Require Import BoundaryNormalSecondEstimate BoundaryTangentialGradientMoment.
From Giusti2003 Require Import BoundaryRestrictedSquareMajorant.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianFullMoment.
Variables (R : realType) (E : choiceType) (n k : nat).
Local Notation Y := (R_n R k).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Variable W : 'I_n.+1 -> 'I_n.+1 -> 'I_k -> E -> R.
Local Notation T i j x := ([ffun l : 'I_k => W i j l x] : Y).
Local Notation Q := (@giusti_10_3_tangential_second_square R E n k (fun i j x => T i j x)).
Local Notation S x := (Q x+(NY (T ord0 ord0 x))^+2).
Local Notation full x := (\sum_(i < n.+1) \sum_(j < n.+1) \sum_(l < k) (W i j l x)^+2).

Lemma giusti_10_3_hessian_square_split x : S x = full x.
Proof.
have eN : (NY (T ord0 ord0 x))^+2 = \sum_(l < k) (W ord0 ord0 l x)^+2.
  rewrite inner_norm_sqr /euclidean_inner_product.
  by apply: eq_bigr=> l _; rewrite ffunE expr2.
rewrite /giusti_10_3_tangential_second_square eN [in RHS]big_ord_recl [in LHS]big_ord_recl.
rewrite [\sum_(j < n.+1) \sum_(_ < k) if (_ == _) && (_ == _) then _ else _]big_ord_recl.
rewrite [\sum_(j < n.+1) \sum_(_ < k) (W ord0 j _ x)^+2]big_ord_recl.
rewrite eqxx andTb big1 ?add0r; last by move=> l _.
rewrite [LHS]addrC -[RHS]addrA.
congr (_+(_+_)).
- apply: eq_bigr=> j _; apply: eq_bigr=> l _.
  by rewrite ?lift_eqF ?andbF ?ffunE.
apply: eq_bigr=> i _; apply: eq_bigr=> j _; apply: eq_bigr=> l _.
by rewrite ?lift_eqF ?andbF ?ffunE.
Qed.

Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable U : set E.
Local Notation nu := (measure_restrict mu U).
Local Notation hn := (measure_restrict_is_measure hm U).
Local Notation L := (total_scalar_lp nu (2:R)%:E).
Local Notation N := (finite_total_scalar_lp_norm nu (2:R)%:E).
Local Notation I g a := (is_measure_integral nu (real_total_integrand g) a%:E).

Theorem giusti_10_3_hessian_component_square_bound b i j l :
  I (fun x => S x) b -> L (W i j l) -> (N (W i j l))^+2 <= b.
Proof.
move=> hb hw.
have hD (A : finType) (f : A -> R) a :
    (forall y, 0 <= f y) -> f a <= \sum_y f y.
  move=> hF; rewrite (bigD1 a) //= lerDl.
  by apply: sumr_ge0=> y _; exact: hF.
have hLe x (hx : U x) : (W i j l x)^+2 <= S x.
  rewrite giusti_10_3_hessian_square_split.
  apply: le_trans (@hD _ _ l (fun z => sqr_ge0 (W i j z x))) _.
  have hN a c : 0 <= \sum_(d < k) (W a c d x)^+2.
    by apply: sumr_ge0=> d _; exact: sqr_ge0.
  apply: le_trans (@hD _ _ j (hN i)) _.
  apply: (@hD _ _ i)=> a.
  by apply: sumr_ge0=> c _; exact: hN.
have [a [ha /andP[_ haB]]] := @giusti_10_3_square_moment_from_majorant R E mu hm U
  (W i j l) (fun x => S x) b hw hb hLe.
have [hW _] := @giusti_10_3_scalar_lp_quadratic_moment R E nu hn (W i j l) hw.
have hEq := EFin_inj (measure_integral_unique hW ha).
by rewrite hEq.
Qed.
End BoundaryHessianFullMoment.
