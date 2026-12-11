(** Giusti (2003), section 8.4, p. 274, and Theorem 10.3, p. 352.
    The gradient error after multiplication by the squared cut-off
    is controlled by the original gradient and value errors. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  Hom HomInner EuclideanHomInnerCharts InnerNorm InnerNormInequalities NormHigherCurveDerivativeUP
  EllipticCutoffDifferential MeasureUP MeasureIntegralUP MeasurableFunctionUP
  SummableRealFunctionUP SummableRealArithmetic VectorDaniellPairingMeasurability
  ExtendedRealOrderLimit RealScalarOrderLimits RealErrorOrderLimit EllipticWeakTestLimits.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section BoundaryCutoffApproximation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Variable T : choiceType.
Variable mu : set T -> \bar R.
Hypothesis hMu : is_measure mu.
Variable zeta : T -> R.
Variable J : T -> Hom X R^o.
Variable L : R.
Hypothesis hL : 0 <= L.
Hypothesis hZeta : forall x, `|zeta x| <= 1.
Hypothesis hJ : forall x q, `|J x q| <= L*NX q.

Local Notation grad v P := (fun x => (zeta x)^+2 *: P x+(2*zeta x)*:
  hom_comp (@scalar_coefficient_linear_map R Y (v x)) (J x)).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Lim0 a := (extended_order_limit (fun j => (a j)%:E) 0).

Lemma giusti_10_3_squared_cutoff_gradient_error (v : T -> Y) (P : T -> H) x :
  (NH (grad v P x))^+2 <= (2+8*L^+2)*((NH (P x))^+2+(NY (v x))^+2).
Proof.
pose Z := hom_comp (@scalar_coefficient_linear_map R Y (v x)) (J x).
have hZ := @elliptic_cutoff_rank_one_bound R m k (J x) (v x) L hL (hJ x).
have hN : NH (grad v P x) <= NH (P x)+2*L*NY (v x).
  apply: le_trans (inner_norm_triangle hH _ _) _.
  have eB : `|2*zeta x| = 2*`|zeta x| by rewrite normrM (ger0_norm (@ler0n R 2)).
  rewrite !inner_normZ (ger0_norm (sqr_ge0 (zeta x))) eB.
  have eSq : (zeta x)^+2 = `|zeta x|^+2 by rewrite -normrX ger0_norm ?sqr_ge0.
  have hSq : (zeta x)^+2 <= 1.
    have h : `|zeta x|^+2 <= (1:R)^+2.
      by rewrite (ler_sqr (normr_ge0 (zeta x)) (@ler01 R)); exact: hZeta.
    by rewrite eSq; move: h; rewrite expr1n.
  have hMul := @ler_wpM2r R _ (inner_norm_nonnegative hH (P x)) _ _ hSq.
  rewrite mul1r in hMul.
  apply: lerD hMul _.
  have hB : 2*`|zeta x| <= (2:R).
    have h := @ler_wpM2l R 2 (@ler0n R 2) _ _ (hZeta x).
    by rewrite mulr1 in h.
  apply: le_trans (@ler_wpM2r R _ (inner_norm_nonnegative hH Z) _ _ hB) _.
  have h := @ler_wpM2l R 2 (@ler0n R 2) _ _ hZ.
  by rewrite mulrA in h.
have hTarget : 0 <= NH (P x)+2*L*NY (v x).
  exact: addr_ge0 (inner_norm_nonnegative hH _) (mulr_ge0 (mulr_ge0 (@ler0n R 2) hL) (inner_norm_nonnegative hY _)).
have hSq : (NH (grad v P x))^+2 <= (NH (P x)+2*L*NY (v x))^+2.
  by rewrite (ler_sqr (inner_norm_nonnegative hH _) hTarget).
apply: le_trans hSq _.
pose a := NH (P x).
pose b := NY (v x).
have hD := sqr_ge0 (a-2*L*b).
have hP := sqr_ge0 a.
have hQ := sqr_ge0 b.
have hLL := sqr_ge0 L.
change ((a+2*L*b)^+2 <= (2+8*L^+2)*(a^+2+b^+2)).
have hE : 2*a^+2+8*L^+2*b^+2-(a+2*L*b)^+2 = (a-2*L*b)^+2 by ring.
have h1 : (a+2*L*b)^+2 <= 2*a^+2+8*L^+2*b^+2 by rewrite -subr_ge0 hE.
apply: le_trans h1 _.
have e : (2+8*L^+2)*(a^+2+b^+2) =
    (2*a^+2+8*L^+2*b^+2)+(8*L^+2*a^+2+2*b^+2) by ring.
have hNonneg : 0 <= 8*L^+2*a^+2+2*b^+2.
  exact: addr_ge0 (mulr_ge0 (mulr_ge0 (@ler0n R 8) hLL) hP) (mulr_ge0 (@ler0n R 2) hQ).
rewrite e.
lra.
Qed.

Theorem giusti_10_3_squared_cutoff_gradient_approximation
    (v : nat -> T -> Y) (P : nat -> T -> H) (a b : nat -> R) :
  (forall j, is_measure_measurable_function mu
    (real_total_integrand (fun x => (NH (grad (v j) (P j) x))^+2))) ->
  (forall j, It (fun x => (NH (P j x))^+2) (a j)) ->
  (forall j, It (fun x => (NY (v j x))^+2) (b j)) ->
  Lim0 a -> Lim0 b ->
  exists c : nat -> R, (forall j, It (fun x => (NH (grad (v j) (P j) x))^+2) (c j)) /\
    Lim0 c.
Proof.
move=> hMeas hA hB hLA hLB.
pose C := 2+8*L^+2.
have hC j : exists c : R, It (fun x => (NH (grad (v j) (P j) x))^+2) c /\
    `|c| <= C*(a j+b j).
  have hMajor := real_total_integral_scale hMu C (real_total_integral_add hMu (hA j) (hB j)).
  apply: (@real_total_dominated_integral R T mu hMu _ _ _ (hMeas j) hMajor).
  move=> x; rewrite ger0_norm ?sqr_ge0 //.
  exact: (@giusti_10_3_squared_cutoff_gradient_error (v j) (P j) x).
have [c hc] := choice hC.
exists c; split; first by move=> j; exact: (hc j).1.
have hE j : `|c j-0| <= C*(a j+b j) by rewrite subr0; exact: (hc j).2.
apply: real_integral_error_comparison_limit hE _.
have hLA' d hd := @extended_finite_order_limit_error R a 0 d hLA hd.
have hLB' d hd := @extended_finite_order_limit_error R b 0 d hLB hd.
have hSum := elliptic_finite_test_affine_limit (1:R) hLA' hLB'.
have hSum0 : Lim0 (fun j => a j+b j).
  apply: real_error_extended_order_limit=> epsilon hEpsilon.
  have [j hj] := hSum _ hEpsilon.
  by exists j=> i hi; move: (hj i hi); rewrite !mul1r addr0.
by move: (real_scalar_order_limit C hSum0); rewrite mulr0.
Qed.
End BoundaryCutoffApproximation.
