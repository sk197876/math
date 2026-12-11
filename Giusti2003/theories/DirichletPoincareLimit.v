(** Giusti (2003), section 10.4, equation (10.62). The Poincaré
    inequality for the compact tests passes to their value and
    gradient limits in quadratic mean. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import ModuleQuotient SubspaceCarrier InnerProductUP InnerNorm InnerNormInequalities NormMetricContinuity
  HilbertFormCompactness RealNormUP MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm
  ExtendedRealOrderLimit RealErrorOrderLimit RealScalarOrderLimits.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient
  SquareIntegrableFields FiniteHilbertProduct DirichletGradientRepresentatives
  DirichletCoordinateSquareConvergence.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletPoincareLimit.
Variables (R : realType) (X : choiceType) (I : finType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation F := (GRing.Lmodule.clone R (X -> R^o) _).
Local Notation W := (@giusti_ltwo_subspace R X mu hm).
Local Notation V := (subspace_space W).
Local Notation valF := (@subspace_val R F W).
Local Notation Z := (@giusti_ltwo_null_subspace R X mu hm).
Local Notation Q := (@module_quotient R V Z).
Local Notation pf := (@giusti_ltwo_field_projection R X I mu hm).
Local Notation hq := (@giusti_ltwo_quotient_inner_product R X mu hm).
Local Notation hField := (@giusti_product_inner_product R Q I (@giusti_ltwo_quotient_pairing R X mu hm) hq).
Local Notation N := (inner_norm hField).
Local Notation scalarNorm := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation Iq f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_10_62_projection_limit_from_coordinates (f : nat -> {ffun I -> V}) (g : {ffun I -> V}) :
  (forall i, Lim (fun j => scalarNorm (fun x => valF (f j i) x-valF (g i) x))) ->
  Lim (fun j => N (pf (f j)-pf g)).
Proof.
move=> hLim.
pose diff j i x := valF (f j i) x-valF (g i) x.
have hL j i : L (diff j i).
  have h := @subspace_valP R F W (f j i-g i).
  by rewrite linearB in h.
have [a [ha hA]] := @giusti_10_62_coordinate_square_convergence R X I mu hm diff hL hLim.
have e j : (N (pf (f j)-pf g))^+2 = a j.
  have h := @giusti_ltwo_field_norm_integral R X I mu hm (f j-g).
  rewrite giusti_ltwo_field_difference in h.
  have eF : (fun x => \sum_(i : I) (valF ((f j-g) i) x)^+2) =
      fun x => \sum_(i : I) (diff j i x)^+2.
    apply: funext=> x; apply: eq_bigr=> i _.
    have eVal : valF (f j i-g i) = diff j i by rewrite /diff linearB.
    by rewrite !ffunE eVal.
  rewrite eF in h.
  exact: EFin_inj (measure_integral_unique h (ha j)).
apply: real_error_extended_order_limit=> epsilon he.
have hE2 : 0 < epsilon^+2 by rewrite exprn_gt0.
have [J hJ] := @extended_finite_order_limit_error R a 0 _ hA hE2.
exists J=> j hj.
have hN := inner_norm_nonnegative hField (pf (f j)-pf g).
have h := hJ j hj.
rewrite -e subr0 (ger0_norm (sqr_ge0 _)) (ltr_sqr hN (ltW he)) in h.
by rewrite subr0 (ger0_norm hN).
Qed.
End DirichletPoincareLimit.

Section LimitPoincareNorms.
Variables (R : realType) (X Y : lmodType R).
Variables (bX : X -> X -> R) (bY : Y -> Y -> R).
Variables (hX : is_inner_product bX) (hY : is_inner_product bY).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Theorem giusti_10_62_poincare_at_limit (rho : R) (u : X) (F : Y) (u_j : nat -> X) (F_j : nat -> Y) :
  Lim (fun j => NX (u_j j-u)) -> Lim (fun j => NY (F_j j-F)) ->
  (forall j, NX (u_j j) <= rho*NY (F_j j)) -> NX u <= rho*NY F.
Proof.
move=> hU hF hP.
have hU' : extended_order_limit (fun j => (NX (u_j j))%:E) (NX u)%:E.
  apply: (@real_integral_error_comparison_limit R _ (fun j => NX (u_j j-u)) _ _ hU)=> j.
  exact: (@real_norm_change_bound R X NX (inner_norm_real_norm hX) (u_j j) u).
have hF' : extended_order_limit (fun j => (NY (F_j j))%:E) (NY F)%:E.
  apply: (@real_integral_error_comparison_limit R _ (fun j => NY (F_j j-F)) _ _ hF)=> j.
  exact: (@real_norm_change_bound R Y NY (inner_norm_real_norm hY) (F_j j) F).
have hRF := @real_scalar_order_limit R _ _ rho hF'.
case: (leP (NX u) (rho*NY F))=> // hBad.
exfalso.
pose mid := (NX u+rho*NY F)/2.
have h1 : ((rho*NY F)%:E < mid%:E)%E.
  by rewrite lte_fin /mid ltr_pdivlMr ?ltr0n // mulrDr !mulr1 ltrD2r.
have h2 : (mid%:E < (NX u)%:E)%E.
  by rewrite lte_fin /mid ltr_pdivrMr ?ltr0n // mulrDr !mulr1 ltrD2l.
have [j hJ] := hU'.1 _ h2.
have [l hL] := hRF.2 _ h1.
have hLeft := hJ (maxn j l) (leq_maxl j l).
have hRight := hL (maxn j l) (leq_maxr j l).
rewrite lte_fin in hLeft hRight.
by have := lt_trans (lt_le_trans hLeft (hP (maxn j l))) hRight; rewrite ltxx.
Qed.
End LimitPoincareNorms.
