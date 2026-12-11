(** Giusti (2003), Proposition 10.1, pp. 350–351, and Theorem 10.3.
    The principal cutoff gradient in (10.8) is the quadratic-mean
    limit of the gradients of the once-cutoff smooth quotients. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  EuclideanHomInnerCharts InnerNorm InnerNormInequalities NormHigherCurveDerivativeUP
  EllipticCutoffDifferential MeasureUP MeasureIntegralUP MeasurableFunctionUP
  SummableRealFunctionUP SummableRealArithmetic VectorDaniellPairingMeasurability
  ExtendedRealOrderLimit RealScalarOrderLimits RealErrorOrderLimit RealFiniteOrderLimitSum.
From Giusti2003 Require Import BoundaryPrincipalEnergy.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundarySingleCutoffLimit.
Variables (R : realType) (m k : nat) (T : choiceType).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Variable mu : set T -> \bar R.
Hypothesis hm : is_measure mu.
Variable zeta : T -> R.
Variable J : T -> Hom X R^o.
Variable L : R.
Hypotheses (hL : 0 <= L) (hZeta : forall x, `|zeta x| <= 1)
  (hJ : forall x q, `|J x q| <= L*NX q).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation Z v := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (v x)) (J x)).
Local Notation W v D := (@giusti_10_1_cutoff_gradient R T H zeta D (Z v)).

Lemma giusti_10_1_single_cutoff_gradient_error (v : T -> Y) (D : T -> H) x :
  (NH (W v D x))^+2 <= 2*((NH (D x))^+2+L^+2*(NY (v x))^+2).
Proof.
have hZ := @elliptic_cutoff_rank_one_bound R m k (J x) (v x) L hL (hJ x).
have hN : NH (W v D x) <= NH (D x)+L*NY (v x).
  apply: le_trans (inner_norm_triangle hH _ _) _.
  rewrite inner_normZ.
  have h := @ler_wpM2r R _ (inner_norm_nonnegative hH (D x)) _ _ (hZeta x).
  by rewrite mul1r in h; exact: lerD h hZ.
have hPos : 0 <= NH (D x)+L*NY (v x) by rewrite addr_ge0 ?mulr_ge0 ?inner_norm_nonnegative.
rewrite -(ler_sqr (inner_norm_nonnegative hH _) hPos) in hN.
apply: le_trans hN _.
have e : 2*((NH (D x))^+2+L^+2*(NY (v x))^+2)-(NH (D x)+L*NY (v x))^+2 =
    (NH (D x)-L*NY (v x))^+2 by ring.
by rewrite -subr_ge0 e sqr_ge0.
Qed.

Theorem giusti_10_1_single_cutoff_gradient_limit (v : T -> Y) (D : T -> H)
    (v_j : nat -> T -> Y) (D_j : nat -> T -> H) (a b : nat -> R) :
  (forall j, I (fun x => (NH (D_j j x-D x))^+2) (a j)) ->
  (forall j, I (fun x => (NY (v_j j x-v x))^+2) (b j)) ->
  (forall j, is_measure_measurable_function mu
    (real_total_integrand (fun x => (NH (W (v_j j) (D_j j) x-W v D x))^+2))) ->
  Lim a -> Lim b ->
  exists c : nat -> R, (forall j, I (fun x => (NH (W (v_j j) (D_j j) x-W v D x))^+2) (c j)) /\ Lim c.
Proof.
move=> hA hB hMeas hLA hLB.
have hC j : exists c : R, I (fun x => (NH (W (v_j j) (D_j j) x-W v D x))^+2) c /\
    `|c| <= 2*(a j+L^+2*b j).
  have hMajor := real_total_integral_scale hm 2
    (real_total_integral_add hm (hA j) (real_total_integral_scale hm (L^+2) (hB j))).
  apply: (@real_total_dominated_integral R T mu hm _ _ _ (hMeas j) hMajor)=> x.
  rewrite (ger0_norm (sqr_ge0 _)).
  have e : W (v_j j) (D_j j) x-W v D x = W (fun y => v_j j y-v y) (fun y => D_j j y-D y) x.
    apply: hom_ext=> q.
    have subE (F K : H) (h : X) : (F-K) h = F h-K h.
      have he : (F-K) h+K h = F h by rewrite -hom_addE subrK.
      by rewrite -he addrK.
    rewrite /giusti_10_1_cutoff_gradient subE !hom_addE !hom_scaleE !hom_compE !subE.
    change (zeta x*:D_j j x q+(J x q)*:v_j j x-(zeta x*:D x q+(J x q)*:v x) =
      zeta x*:(D_j j x q-D x q)+(J x q)*:(v_j j x-v x)).
    by rewrite !scalerBr opprD addrACA.
  rewrite e.
  exact: (@giusti_10_1_single_cutoff_gradient_error (fun y => v_j j y-v y) (fun y => D_j j y-D y) x).
have [c hc] := choice hC.
exists c; split; first by move=> j; exact: (hc j).1.
have hBound j : `|c j-0| <= 2*(a j+L^+2*b j) by rewrite subr0; exact: (hc j).2.
apply: real_integral_error_comparison_limit hBound _.
have hBL := @real_scalar_order_limit R b 0 (L^+2) hLB.
rewrite mulr0 in hBL.
have hS := @real_finite_order_limit_sum R _ _ 0 0 hLA hBL.
rewrite add0r in hS.
by move: (real_scalar_order_limit 2 hS); rewrite mulr0.
Qed.
End BoundarySingleCutoffLimit.
