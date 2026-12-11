(** Giusti (2003), §8.4, p. 274, and Theorem 10.3, p. 352.
    The three signed pairings of (10.4) pass through quadratic
    convergence of the values and gradients of compact tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric InnerProductUP
  InnerNorm InnerMetric HilbertFormCompactness LinearBasis
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticPartialEnergy
  PartialFunctionBasic MeasurableFunctionUP MeasureUP MeasureIntegralUP MeasureLpNormUP MeasureLpNorm
  SummableRealFunctionUP ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum RealFiniteOrderLimitSum.
From Giusti2003 Require Import BoundaryEnergyPassage.
From Giusti2003 Require Import DirichletVolumeLoadPassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryWeakTestPassage.
Variables (R : realType) (X : choiceType) (Y H : lmodType R).
Variable dot : Y -> Y -> R.
Hypothesis hDot : is_inner_product dot.
Variable B : H -> H -> R.
Hypothesis hB : is_inner_product B.
Variables k l : nat.
Variable basisY : 'I_k -> Y.
Variable basisH : 'I_l -> H.
Hypotheses (hBasisY : is_basis basisY) (hBasisH : is_basis basisH).
Local Notation NY := (inner_norm hDot).
Local Notation YT := (inner_metric_space hDot).
Local Notation NH := (inner_norm hB).
Local Notation GH := (inner_norm_real_norm hB).
Local Notation HT := (inner_metric_space hB).
Local Notation HN := (real_norm_metric_space GH).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable A : X -> S_m H R^o 2.
Local Notation I f z := (is_measure_integral mu (real_total_integrand f) z%:E).
Local Notation YF f := (partial_function_total (f : X -> YT)).
Local Notation HF f := (partial_function_total (f : X -> HT)).
Local Notation HFN f := (partial_function_total (f : X -> HN)).
Local Notation MY f := (is_measure_measurable_function mu (YF f)).
Local Notation MH f := (is_measure_measurable_function mu (HF f)).
Local Notation MHN f := (is_measure_measurable_function mu (HFN f)).
Local Notation L z b := (extended_order_limit (fun j => (z j)%:E) (b%:E)).
Local Notation energy f g := (fun x => elliptic_form_value (A x) (f x) (g x)).
Local Notation E f g := (elliptic_partial_energy_integrand A (HFN f) (HFN g)).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).

Theorem giusti_10_3_weak_test_passage (Du F : X -> H) (g theta : X -> Y) (Dtheta : X -> H)
    (theta_j : nat -> X -> Y) (Dtheta_j : nat -> X -> H)
    (M s t a b c d : R) (err errD : nat -> R) :
  0 < M ->
  (forall x, (symmetric_operator_norm GH.1 (fun t : R^o => (`|t|)%R) (A x) <= M%:E)%E) ->
  MHN Du -> MHN Dtheta -> is_measure_measurable_function mu (E Du Dtheta) ->
  measure_lp_norm mu NH 2 (HFN Du) = s%:E ->
  measure_lp_norm mu NH 2 (HFN Dtheta) = t%:E ->
  MY g -> MY theta -> I (SqY g) a -> I (SqY theta) b ->
  MH F -> MH Dtheta -> I (SqH F) c -> I (SqH Dtheta) d ->
  (forall j, MY (fun x => theta_j j x-theta x) /\ 0 <= err j /\
    I (SqY (fun x => theta_j j x-theta x)) (err j)) ->
  L err 0 ->
  (forall j, MH (fun x => Dtheta_j j x-Dtheta x) /\
    is_measure_measurable_function mu (E Du (fun x => Dtheta_j j x-Dtheta x)) /\
    0 <= errD j /\ I (SqH (fun x => Dtheta_j j x-Dtheta x)) (errD j)) ->
  L errD 0 ->
  (forall j, exists qr : R*R,
    I (fun x => B (F x) (Dtheta_j j x)) qr.1 /\
    I (fun x => dot (g x) (theta_j j x)) qr.2 /\
    I (energy Du (Dtheta_j j)) (qr.1+qr.2)) ->
  exists q r : R, I (fun x => B (F x) (Dtheta x)) q /\
    I (fun x => dot (g x) (theta x)) r /\ I (energy Du Dtheta) (q+r).
Proof.
move=> hM hA hDu hDt hE hS hT hg hTheta hg2 hTheta2 hF hDtM hF2 hDt2 hErr hL hErrD hLD hTest.
have [v hv] := choice hTest.
have [q [hq [_ hLq]]] := @giusti_10_62_volume_load_passage
  R X H B hB l basisH hBasisH mu hm F Dtheta Dtheta_j c d errD (fun j => (v j).1)
  hF hDtM hF2 hDt2 (fun j => conj (hErrD j).1 (hErrD j).2.2) hLD (fun j => (hv j).1).
have [r [hr [_ hLr]]] := @giusti_10_62_volume_load_passage
  R X Y dot hDot k basisY hBasisY mu hm g theta theta_j a b err (fun j => (v j).2)
  hg hTheta hg2 hTheta2 hErr hL (fun j => (hv j).2.1).
have [z [hz hLz]] := @giusti_10_3_weak_energy_passage R X H B hB mu hm A M hM hA
  Du Dtheta Dtheta_j s t errD (fun j => (v j).1+(v j).2) hDu hDt hE hS hT
  (fun j => (hErrD j).1) (fun j => (hErrD j).2.1) (fun j => (hErrD j).2.2)
  hLD (fun j => (hv j).2.2).
have hLsum := @real_finite_order_limit_sum R _ _ _ _ hLq hLr.
have eZ : z = q+r := EFin_inj (@extended_order_limit_unique R _ _ _ hLz hLsum).
rewrite eZ in hz.
by exists q, r; split=> //.
Qed.
End BoundaryWeakTestPassage.
