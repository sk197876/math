(** Giusti (2003), Proposition 10.1, pp. 350–351, and Theorem 10.3,
    (10.11). Combine the tested weak equation, tangential summation
    by parts and the estimates of the commutator and the two loads. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates LinearBasis HilbertFormCompactness RealNormUP NormMetric Hom EuclideanHomInnerCharts
  SymmetricForms EllipticSystemForms DifferenceQuotientBasics
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP.
From Giusti2003 Require Import BoundaryPrincipalEnergy BoundaryPrincipalMoment BoundaryCoefficientIntegration.
From Giusti2003 Require Import BoundaryDivergenceTestLoad.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTangentialTestedEstimate.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation U := [set x : E | 0 < normal x].
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n.+1) U).
Variable e : X.
Hypothesis hE : normal e = 0.
Variable t : R.
Local Notation Q f := (difference_quotient_dir f e t).
Local Notation B f := (difference_quotient_dir f e (-t)).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variable A : X -> S_m H R^o 2.
Variable Du F : X -> H.
Variable g v : X -> Y.
Variable zeta : X -> R.
Variable Z : X -> H.
Variables (bH : nat) (basisH : 'I_bH -> H).
Hypothesis hBasisH : is_basis basisH.
Local Notation P := (Q Du).
Local Notation Aplus := (fun x => A (x+t*:e)).
Local Notation W := (@giusti_10_1_cutoff_gradient R E H zeta P Z).
Local Notation V := (@giusti_10_1_squared_cutoff_gradient R E H zeta P Z).
Local Notation comm := (fun x => elliptic_form_value (Q A x) (Du x) (V x)).
Local Notation e0 x p q := (elliptic_form_value (A x) p q).
Local Notation e1 x p q := (elliptic_form_value (Aplus x) p q).
Local Notation MH f := (is_measure_measurable_function mu (partial_function_total (f : E -> HT))).
Local Notation MY f := (is_measure_measurable_function mu (partial_function_total (f : E -> YT))).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation dotY := (@euclidean_inner_product R k).

Theorem giusti_10_3_tangential_cutoff_estimate_from_weak_test
    (a0 b0 a1 b1 q r a d p c w z alpha M C f G cV cv : R) :
  0 < alpha -> 0 <= w -> 0 <= z ->
  I (fun x => e0 x (Du x) (V x)) a0 -> I (fun x => e0 x (Du x) (V (x+(-t)*:e))) b0 ->
  I (fun x => dotH (F x) (V x)) a1 -> I (fun x => dotH (F x) (V (x+(-t)*:e))) b1 ->
  I (fun x => dotH (F x) (B V x)) q -> I (fun x => dotY (g x) (B v x)) r ->
  I (fun x => e0 x (Du x) (B V x)) (q+r) ->
  I (fun x => e1 x (W x) (W x)) a -> I (fun x => e1 x (Z x) (Z x)) d ->
  I (fun x => e1 x (P x) (V x)) p -> I comm c ->
  alpha*w^+2 <= a -> d <= M*z^+2 -> `|c| <= C*(w+z) ->
  I (SqH W) (w^+2) -> I (SqH Z) (z^+2) ->
  MH (Q F) -> MH V -> MY g -> MY (B v) ->
  I (SqH (Q F)) f -> I (SqH V) cV -> cV <= (w+z)^+2 ->
  I (SqY g) G -> I (SqY (B v)) cv -> cv <= (w+z)^+2 ->
  is_measure_measurable_function mu (real_total_integrand (SqH (fun x => zeta x*:P x))) ->
  exists h, I (SqH (fun x => zeta x*:P x)) h /\
    h <= 2*((2*M+1)/alpha+1)*z^+2 +
      2*((alpha+1)/alpha^+2)*(C+(Num.sqrt f+Num.sqrt G))^+2.
Proof.
move=> hAlpha hw hz ha0 hb0 ha1 hb1 hq hr hEq ha hd hp hc hCoercive hZ hCom hW hZm
  hF hV hg hv hf hCV hCvb hG hCv hCvb' hMeas.
have hShift := @giusti_10_3_shift_weak_test_coefficient_term R n k e hE t A Du V
  a0 b0 (q+r) ha0 hb0 hEq.
have hLoad := @giusti_10_1_test_load_estimate R n e hE t H dotH hH bH basisH hBasisH
  Y dotY hY k (@coordinate_basis R k) (@coordinate_basisP R k)
  F V g v a1 b1 q r f cV G cv (w+z) (addr_ge0 hw hz)
  ha1 hb1 hq hr hF hV hg hv hf hCV hCvb hG hCv hCvb'.
exact: (@giusti_10_3_tangential_principal_tested_estimate R E H dotH hH mu hm
  zeta P Z Aplus comm alpha M w z C (Num.sqrt f+Num.sqrt G) a d p c (q+r)
  hAlpha hp hd ha hc hShift hCoercive hZ hCom hLoad hW hZm hMeas).
Qed.
End BoundaryTangentialTestedEstimate.
