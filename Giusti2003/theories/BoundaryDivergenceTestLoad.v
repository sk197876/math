(** Giusti (2003), §8.4, p. 274, and Proposition 10.1, p. 351.
    Move the tangential difference quotient from the test gradient
    onto the divergence data by (8.5), retaining the signed integral.
    Estimate this pairing and the volume load by Schwarz's inequality. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates LinearBasis HilbertFormCompactness RealNormUP NormMetric Bilinear InnerProductUP
  EuclideanAdditiveGroup EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralUniqueness EllipticSymbolOperator MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP
  SummableRealArithmetic DifferenceQuotientBasics.
From Giusti2003 Require Import TangentialDifferenceIntegration BoundaryVolumeLoad.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryDivergenceTestLoad.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n.+1).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n.+1)).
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
Variable H : lmodType R.
Variable dotH : H -> H -> R.
Hypothesis hH : is_inner_product dotH.
Local Notation NH := (inner_norm hH).
Local Notation HT := (inner_metric_space hH).
Variables (k : nat) (basisH : 'I_k -> H).
Hypothesis hBasisH : is_basis basisH.
Local Notation MH f := (is_measure_measurable_function mu (partial_function_total (f : E -> HT))).
Local Notation SqH f := (fun x => (NH (f x))^+2).

Theorem giusti_8_5_tangential_divergence_load (F V : X -> H) a b q :
  I (fun x => dotH (F x) (V x)) a ->
  I (fun x => dotH (F x) (V (x+(-t)*:e))) b ->
  I (fun x => dotH (F x) (B V x)) q ->
  I (fun x => dotH (Q F x) (V x)) (-q).
Proof.
move=> hA hB hQ.
have eOld : (fun x => dotH (F x) (B V x)) =
    fun x => t^-1*(dotH (F x) (V x)-dotH (F x) (V (x+(-t)*:e))).
  apply: funext=> x.
  rewrite /difference_quotient_dir (bilZr (inner_bilinear hH)) (bilBr (inner_bilinear hH)) invrN.
  rewrite scalar_scaleE; ring.
rewrite eOld in hQ.
have hOld := real_total_integral_scale hm t^-1 (real_total_integral_subtract hm hA hB).
have eQ := EFin_inj (measure_integral_unique hQ hOld).
pose g x := dotH (F x) (V (x+(-t)*:e)).
have hShift := @giusti_8_1_tangential_translate_integral R n e hE t g b hB.
have eShift : (fun x => g (@euclidean_translation R n.+1 (t*:e) x)) =
    fun x => dotH (F (x+t*:e)) (V x).
  apply: funext=> x.
  have he : @euclidean_translation R n.+1 (t*:e) x+(-t)*:e = x.
    by rewrite /euclidean_translation scaleNr addrC addrA addNr add0r.
  by rewrite /g he /euclidean_translation addrC.
rewrite eShift in hShift.
have hNew := real_total_integral_scale hm t^-1 (real_total_integral_subtract hm hShift hA).
have eNew : (fun x => dotH (Q F x) (V x)) =
    fun x => t^-1*(dotH (F (x+t*:e)) (V x)-dotH (F x) (V x)).
  apply: funext=> x.
  by rewrite /difference_quotient_dir (bilZl (inner_bilinear hH)) (bilBl (inner_bilinear hH)) scalar_scaleE.
by rewrite eQ -mulrN opprB eNew.
Qed.

Variable Y : lmodType R.
Variable dotY : Y -> Y -> R.
Hypothesis hY : is_inner_product dotY.
Local Notation NY := (inner_norm hY).
Local Notation YT := (inner_metric_space hY).
Variables (l : nat) (basisY : 'I_l -> Y).
Hypothesis hBasisY : is_basis basisY.
Local Notation MY f := (is_measure_measurable_function mu (partial_function_total (f : E -> YT))).
Local Notation SqY f := (fun x => (NY (f x))^+2).

Theorem giusti_10_1_test_load_estimate (F V : X -> H) (g v : X -> Y)
    (a b q r alpha beta gamma delta T : R) :
  0 <= T ->
  I (fun x => dotH (F x) (V x)) a ->
  I (fun x => dotH (F x) (V (x+(-t)*:e))) b ->
  I (fun x => dotH (F x) (B V x)) q -> I (fun x => dotY (g x) (B v x)) r ->
  MH (Q F) -> MH V -> MY g -> MY (B v) ->
  I (SqH (Q F)) alpha -> I (SqH V) beta -> beta <= T^+2 ->
  I (SqY g) gamma -> I (SqY (B v)) delta -> delta <= T^+2 ->
  `|q+r| <= (Num.sqrt alpha+Num.sqrt gamma)*T.
Proof.
move=> hT hA hB hQ hR hF hV hg hv hAlpha hBeta hBetaT hGamma hDelta hDeltaT.
have hDiv := @giusti_8_5_tangential_divergence_load F V a b q hA hB hQ.
have [q1 [hq1 hDivBound]] := @giusti_10_1_volume_load_of_square_bound R E H dotH hH
  k basisH hBasisH mu hm (Q F) V alpha beta (T^+2) hF hV hAlpha hBeta hBetaT.
have [r1 [hr1 hVolBound]] := @giusti_10_1_volume_load_of_square_bound R E Y dotY hY
  l basisY hBasisY mu hm g (B v) gamma delta (T^+2) hg hv hGamma hDelta hDeltaT.
rewrite (EFin_inj (measure_integral_unique hq1 hDiv)) normrN sqrtr_sqr (ger0_norm hT) in hDivBound.
rewrite (EFin_inj (measure_integral_unique hr1 hR)) sqrtr_sqr (ger0_norm hT) in hVolBound.
by rewrite mulrDl; apply: le_trans (ler_normD _ _) (lerD hDivBound hVolBound).
Qed.
End BoundaryDivergenceTestLoad.
