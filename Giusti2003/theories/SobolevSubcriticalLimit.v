(** Giusti (2003), section 3.3, Theorem 3.9(i), equation (3.17).
    Apply (3.14) to differences of the compact approximants to obtain
    a Cauchy sequence at the larger exponent, then pass both norms
    in the inequality to their limits. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness EllipticScalarGradient RealNormUP NormMetric Hom
  NormClassOneUP FiniteCoordinates ConjugateExponents MeasureUP TotalScalarLpUP
  TotalScalarLpFiniteSeminorm RealErrorOrderLimit ExtendedRealOrderLimit RealScalarOrderLimits.
From GT2001 Require Import SobolevClassicalGradient.
From Giusti2003 Require Import SobolevCriticalExponents SobolevSubcriticalTheorem.
From Giusti2003 Require Import SobolevDerivativeDifference SobolevLpNormContinuity
  SobolevClassicalGradientLength SobolevGradientLpDifference SobolevStrongerLpLimit SobolevMorreyUniformLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevSubcriticalLimit.
Variables (R : realType) (n : nat).
Local Notation m := (n.+2).
Local Notation X := (R_n R m).
Local Notation H := (Hom X R^o).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NH := (inner_norm (@elliptic_scalar_gradient_productP R m)).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation E := (inner_metric_space hX).
Local Notation grad := (@gt_classical_gradient R m).
Local Notation L t f := (total_scalar_lp Leb t%:E f).
Local Notation N t f := (finite_total_scalar_lp_norm Leb t%:E f).
Local Notation err f g := (fun x : X => f x-g x).
Local Notation length F := (fun x : X => NX (F x)).
Local Notation ge F G := (fun x : X => NX (F x-G x)).
Local Notation lim f b := (extended_order_limit (fun i => (f i)%:E) b).
Variables (p : R) (K : set E) (u : X -> R^o) (W : X -> X).
Hypotheses (hp : 1 < p) (hpm : p < m%:R) (hK : compact K).
Variables (v : nat -> X -> R^o) (D : nat -> X -> H).
Hypotheses
  (hv : forall i, is_norm_class_one_field NX NS setT (v i) (D i))
  (hOff : forall i x, ~ K x -> v i x=0).
Local Notation pStar := ((m%:R : R) * p / (m%:R-p)).
Local Notation C := ((m%:R : R) * (p-1) / (m%:R-p)+1).

Theorem giusti_3_9_subcritical_limit :
  L p u -> L p (length W) -> (forall i, L p (v i) /\ L p (ge (grad (D i)) W)) ->
  lim (fun i => N p (err (v i) u)) 0 ->
  lim (fun i => N p (ge (grad (D i)) W)) 0 ->
  L pStar u /\ N pStar u <= C*N p (length W).
Proof.
move=> hu hW hLp hVlim hDlim.
have [hR [eQ eP]] := @giusti_3_7_critical_exponents R m p hp hpm.
have hC : 0 < C := addr_gt0 hR ltr01.
have hP : 0 < (m%:R-p : R) by rewrite subr_gt0.
have hStar : 1 <= pStar.
  have hM : 0 < (m%:R : R) := lt_trans (lt_trans ltr01 hp) hpm.
  apply: le_trans (ltW hp) _.
  rewrite ler_pdivlMr // -mulrC (ler_pM2r (lt_trans ltr01 hp)).
  have e : (m%:R : R)-(m%:R-p)=p by ring.
  by rewrite -subr_ge0 e; exact: ltW (lt_trans ltr01 hp).
have hOne i :
    L p (length (grad (D i))) /\ L pStar (v i) /\
    N pStar (v i) <= C*N p (length (grad (D i))).
  have h := @giusti_3_7_compact_subcritical R n (v i) (D i) K p (hv i) hK (@hOff i) hp hpm.
  have eL : (fun x : X => NH (D i x)) = length (grad (D i)).
    by apply: funext=> x; rewrite giusti_3_9_classical_gradient_length.
  by rewrite eL in h.
have hDiff i j :
    L p (ge (grad (D i)) (grad (D j))) /\
    N pStar (err (v i) (v j)) <= C*N p (ge (grad (D i)) (grad (D j))).
  have h1 := @giusti_3_9_class_one_difference R X NX GX setT (v i) (v j) (D i) (D j) (hv i) (hv j).
  have off x : ~ K x -> err (v i) (v j) x=0 by move=> hx; rewrite !(@hOff _ x hx) subr0.
  have h := @giusti_3_7_compact_subcritical R n (err (v i) (v j)) (err (D i) (D j))
      K p h1 hK off hp hpm.
  have eL : (fun x : X => NH (D i x-D j x)) = ge (grad (D i)) (grad (D j)).
    apply: funext=> x.
    by rewrite -(@giusti_3_9_classical_gradient_subtract R m (D i) (D j) x)
      giusti_3_9_classical_gradient_length.
  by rewrite eL in h; split; [exact: h.1|exact: h.2.2].
have hCauchy eps : 0 < eps -> exists j, forall i k,
    (j <= i)%N -> (j <= k)%N -> N pStar (err (v i) (v k)) < eps.
  move=> he.
  pose d := eps/(C+C).
  have hCC := addr_gt0 hC hC.
  have hd : 0 < d by rewrite /d divr_gt0.
  have [j hj] := hDlim.2 d%:E ltac:(by rewrite lte_fin).
  exists j=> i k hi hk.
  apply: le_lt_trans (hDiff i k).2 _.
  pose F := grad (D i).
  pose G := grad (D k).
  have hPair := (@giusti_3_9_pairwise_gradient_error R E X NX GX Leb hm p F G W
    (hDiff i k).1.2.1 (hLp i).2 (hLp k).2).2.
  apply: le_lt_trans (@ler_wpM2l R C (ltW hC) _ _ hPair) _.
  have hiB := hj i hi.
  have hkB := hj k hk.
  rewrite !lte_fin in hiB hkB.
  have hB := ltrD hiB hkB.
  have e : C*(d+d)=eps.
    have e1 : C*(d+d)=d*(C+C) by ring.
    by rewrite e1 /d divfK ?gt_eqF.
  by rewrite -e (ltr_pM2l hC).
have [huS hL] := @giusti_3_9_stronger_lp_limit R E Leb hm p pStar v u (ltW hp) hStar hu
  (fun i => conj (hLp i).1 (hOne i).2.1) hVlim hCauchy.
have hLimLS := @giusti_3_9_lp_norm_continuous R E Leb hm pStar v u huS (fun i => (hOne i).2.1) hL.
have hGradLim : lim (fun i => N p (length (grad (D i)))) (N p (length W))%:E.
  apply: (@real_integral_error_comparison_limit R _ (fun i => N p (ge (grad (D i)) W)) _ _ hDlim).
  move=> i; apply: le_trans (@giusti_3_9_lp_norm_difference R E Leb hm p _ _ (hOne i).1 hW) _.
  exact: (@giusti_3_9_gradient_length_error R E X NX GX Leb hm p _ _ (hOne i).1 hW (hLp i).2).
split=> //.
exact: (@giusti_3_9_real_limit_inequality R (fun i => N pStar (v i)) (fun i => C*N p (length (grad (D i))))
  _ _ hLimLS (@real_scalar_order_limit R _ _ C hGradLim) (fun i => (hOne i).2.2)).
Qed.
End SobolevSubcriticalLimit.
