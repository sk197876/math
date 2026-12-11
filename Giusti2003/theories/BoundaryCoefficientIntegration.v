(** Giusti (2003), Proposition 10.1, pp. 350–351, and Theorem 10.3,
    p. 352. Tangential summation by parts in the coefficient term
    gives the shifted principal coefficient and the coefficient
    difference term in the integrated expression. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  FiniteCoordinates EuclideanAdditiveGroup EuclideanLebesgueDimensions Hom
  Bilinear SymmetricForms EllipticSystemForms EllipticSymbolOperator DifferenceQuotientBasics MeasureUP
  MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic.
From Giusti2003 Require Import TangentialDifferenceIntegration DifferenceQuotientCoefficients.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCoefficientIntegration.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n.+1)).
Local Notation Y := (R_n R k).
Local Notation H := (Hom (R_n R n.+1) Y).
Local Notation normal := (@coordinate_head R n).
Local Notation U := [set x : X | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation mu := (measure_restrict Leb U).
Local Notation hMu := (measure_restrict_is_measure hLeb U).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variable e : X.
Hypothesis hE : normal e = 0.
Variable t : R.
Local Notation F := (@euclidean_translation R n.+1 (t*:e)).
Local Notation D f := (difference_quotient_dir f e t).
Variable A : X -> S_m H R^o 2.
Variables P Q : X -> H.
Local Notation form x := (elliptic_form_value (A x)).

Theorem giusti_10_1_integrated_difference_coefficient a b :
  It (fun x => form x (P x) (Q x)) a ->
  It (fun x => form x (P x) (Q (x+(-t)*:e))) b ->
  It (fun x => form x (P x) (difference_quotient_dir Q e (-t) x)) (t^-1*(a-b)) /\
  It (fun x =>
    form (x+t*:e) (D P x) (Q x)+elliptic_form_value (D A x) (P x) (Q x)) (t^-1*(b-a)).
Proof.
move=> hA hB.
split.
- have hTest := real_total_integral_scale hMu t^-1 (real_total_integral_subtract hMu hA hB).
  have eTest : (fun x => t^-1*(form x (P x) (Q x)-form x (P x) (Q (x+(-t)*:e)))) =
      fun x => form x (P x) (difference_quotient_dir Q e (-t) x).
    apply: funext=> x.
    have hBil := (elliptic_form_symmetric_bilinear (A x)).1.
    rewrite /difference_quotient_dir (bilZr hBil) (bilBr hBil) invrN.
    rewrite scalar_scaleE; ring.
  by rewrite eTest in hTest.
pose w x := form x (P x) (Q (x+(-t)*:e)).
have hShift := @giusti_8_1_tangential_translate_integral R n e hE t w b hB.
have eShift : (fun x => w (F x)) = fun x => form (x+t*:e) (P (x+t*:e)) (Q x).
  apply: funext=> x.
  have eX : F x+(-t)*:e = x by rewrite /euclidean_translation scaleNr addrC addrA addNr add0r.
  by rewrite /w eX /euclidean_translation addrC.
rewrite eShift in hShift.
have hMoved := real_total_integral_scale hMu t^-1 (real_total_integral_subtract hMu hShift hA).
have eMoved : (fun x => t^-1*
    (form (x+t*:e) (P (x+t*:e)) (Q x)-form x (P x) (Q x))) =
    fun x => form (x+t*:e) (D P x) (Q x)+elliptic_form_value (D A x) (P x) (Q x).
  apply: funext=> x.
  exact: (@giusti_10_1_difference_coefficient_pair R (R_n R n.+1) Y A P x e t (Q x)).
by rewrite eMoved in hMoved.
Qed.
Theorem giusti_10_3_shift_weak_test_coefficient_term a b r :
  It (fun x => form x (P x) (Q x)) a ->
  It (fun x => form x (P x) (Q (x+(-t)*:e))) b ->
  It (fun x => form x (P x) (difference_quotient_dir Q e (-t) x)) r ->
  It (fun x =>
    form (x+t*:e) (D P x) (Q x)+elliptic_form_value (D A x) (P x) (Q x)) (-r).
Proof.
move=> hA hB hR.
have [hOld hNew] := @giusti_10_1_integrated_difference_coefficient a b hA hB.
have eR := EFin_inj (measure_integral_unique hR hOld).
by rewrite eR -mulrN opprB.
Qed.
End BoundaryCoefficientIntegration.
