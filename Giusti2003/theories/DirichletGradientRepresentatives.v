(** Giusti (2003), Theorem 10.15, pp. 368–369.
    Convergence of gradients in the Hilbert space gives convergence
    of their actual representatives in each coordinate and in the
    integral of their squared length. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import ModuleQuotient SubspaceCarrier InnerNorm HilbertSpaceUP
  MeasureUP MeasureIntegralUP SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP
  ExtendedRealOrderLimit RealErrorOrderLimit.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient
  SquareIntegrableFields FiniteHilbertProduct.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletGradientRepresentatives.
Variables (R : realType) (X : choiceType) (I : finType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation F := (GRing.Lmodule.clone R (X -> R^o) _).
Local Notation W := (@giusti_ltwo_subspace R X mu hm).
Local Notation V := (subspace_space W).
Local Notation valF := (@subspace_val R F W).
Local Notation Z := (@giusti_ltwo_null_subspace R X mu hm).
Local Notation Q := (@module_quotient R V Z).
Local Notation P := (@quotient_projection R V Z).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R X mu hm).
Local Notation hq := (@giusti_ltwo_quotient_inner_product R X mu hm).
Local Notation hField := (@giusti_product_inner_product R Q I Bq hq).
Local Notation N := (inner_norm hField).
Local Notation pf := (@giusti_ltwo_field_projection R X I mu hm).
Local Notation scalarNorm := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Lemma giusti_ltwo_field_difference (f g : {ffun I -> V}) : pf (f-g) = pf f-pf g.
Proof.
by apply/ffunP=> i; rewrite /giusti_ltwo_field_projection !ffunE linearB.
Qed.

Lemma giusti_10_15_gradient_coordinate_distance (f g : {ffun I -> V}) i :
  scalarNorm (fun x => valF (f i) x-valF (g i) x) <= N (pf f-pf g).
Proof.
have h := @giusti_product_coordinate_norm R Q I Bq hq (pf (f-g)) i.
have e : pf (f-g) i = P (f i-g i) by rewrite /giusti_ltwo_field_projection !ffunE.
rewrite e giusti_ltwo_quotient_normE giusti_ltwo_field_difference in h.
have eVal : valF (f i-g i) = (fun x => valF (f i) x-valF (g i) x) by rewrite linearB.
by rewrite eVal in h.
Qed.

Theorem giusti_10_15_gradient_representative_limit (f : nat -> {ffun I -> V}) (g : {ffun I -> V}) :
  Lim (fun j => N (pf (f j)-pf g)) ->
  (forall i, Lim (fun j => scalarNorm (fun x => valF (f j i) x-valF (g i) x))) /\
  exists a : nat -> R,
    (forall j, It (fun x => \sum_(i : I) (valF (f j i) x-valF (g i) x)^+2) (a j)) /\ Lim a.
Proof.
move=> hLim; split.
- move=> i; apply: (@real_integral_error_comparison_limit R _ (fun j => N (pf (f j)-pf g)) 0);
    last exact: hLim.
  move=> j; rewrite subr0.
  have hN := @function_seminorm_nonnegative R X (total_scalar_lp mu (2:R)%:E) scalarNorm
    (@finite_total_scalar_lp_norm_laws R X mu hm (2:R)%:E)
    (valF (f j i-g i)) (@subspace_valP R F W (f j i-g i)).
  rewrite linearB in hN.
  by rewrite (ger0_norm hN); exact: giusti_10_15_gradient_coordinate_distance.
exists (fun j => (N (pf (f j)-pf g))^+2); split.
- move=> j.
  have hI := @giusti_ltwo_field_norm_integral R X I mu hm (f j-g).
  rewrite giusti_ltwo_field_difference in hI.
  have e : (fun x => \sum_(i : I) (valF ((f j-g) i) x)^+2) =
      fun x => \sum_(i : I) (valF (f j i) x-valF (g i) x)^+2.
    apply: funext=> x; apply: eq_bigr=> i _.
    have eCoord : (f j-g) i = f j i-g i by rewrite !ffunE.
    by rewrite eCoord linearB.
  by rewrite e in hI.
apply: real_error_extended_order_limit=> epsilon hepsilon.
have hE : 0 < Num.sqrt epsilon by rewrite sqrtr_gt0.
have [J hJ] := @extended_finite_order_limit_error R (fun j => N (pf (f j)-pf g)) 0 _ hLim hE.
exists J=> j hj.
have h := hJ j hj.
have hN := inner_norm_nonnegative hField (pf (f j)-pf g).
rewrite subr0 (ger0_norm hN) -(ltr_sqr hN (ltW hE)) (sqr_sqrtr (ltW hepsilon)) in h.
by rewrite subr0 (ger0_norm (sqr_ge0 _)).
Qed.
End DirichletGradientRepresentatives.
