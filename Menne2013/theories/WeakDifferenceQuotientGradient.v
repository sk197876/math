(** Menne (2013), Lemma 3.6, p. 725. The gradient of
    the weak difference quotient is the quotient of the
    original weak gradients on each common interior domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions FiniteCoordinates
  InnerNorm InnerMetric NormDifferentialUP MeasureUP MeasureRestriction MeasureIntegralUP
  TotalScalarLpUP TotalScalarLpClosure SummableRealFunctionUP.
From Giusti2003 Require Import BoundaryTranslationWeakDerivative BoundaryWeakDerivativeRestriction
  BoundaryTranslationPatch BoundaryScalarMeasurePullback.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevLinearFamilies MollificationLpRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakDifferenceQuotientGradient.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (z : X) (h : R).
Local Notation tau := (fun x : T => (z+x : T)).
Variables (U P W : set T).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hP : forall x, P x -> norm_domain_interior NX P x)
  (hW : forall x, W x -> norm_domain_interior NX W x)
  (hUP : tau @` P=U) (hWU : W `<=` U) (hWP : W `<=` P)
  (hUM : measure_measurable Leb U) (hPM : measure_measurable Leb P) (hWM : measure_measurable Leb W).
Local Notation mu Q := (measure_restrict Leb Q).
Local Notation hm Q := (measure_restrict_is_measure hLeb Q).
Local Notation L Q := (total_scalar_lp (mu Q) (2:R)%:E).
Variables massP massW : R.
Hypotheses (hMP0 : 0 <= massP) (hMW0 : 0 <= massW)
  (hMP : mu P setT=massP%:E) (hMW : mu W setT=massW%:E).

Local Lemma scalar_ltwo_restrict (V : set T) (f : X -> R) : W `<=` V -> L V f -> L W f.
Proof.
move=> hWV hF.
have hM := @measure_restrict_measurable R T Leb V W hWM.
have hR := (@gt_7_2_restriction_lp_bound R T (mu V) (hm V) 2 (ler1n R 2) W hM f hF).1.
have e : measure_restrict (mu V) W=mu W.
  apply: funext=> S; rewrite /measure_restrict.
  congr (Leb _); apply/seteqP; split=> x; first by move=> [].
  by move=> [hx hs]; split; [exact: hWV|split].
by rewrite e in hR.
Qed.

Theorem menne_3_6_scalar_weak_difference_quotient (j : 'I_m) (u v : X -> R) b :
  L U u -> L U v ->
  is_measure_integral (mu U) (real_total_integrand (fun x => (v x)^+2)) b%:E ->
  has_weak_derivative hU (gt_one_coordinate_multiindex j) u v ->
  L W (fun x => h^-1*(u (tau x)-u x)) /\
  L W (fun x => h^-1*(v (tau x)-v x)) /\
  has_weak_derivative hW (gt_one_coordinate_multiindex j)
    (fun x => h^-1*(u (tau x)-u x)) (fun x => h^-1*(v (tau x)-v x)).
Proof.
move=> hu hv hb hWeak.
have [hVP [_ hDV]] := @giusti_10_1_translated_weak_derivative R m z P U hP hU hUP hPM hUM
  massP hMP0 hMP j u v b hu hv hb hWeak.
have hPush := @giusti_10_1_translation_patch_pushforward R m z P.
rewrite hUP in hPush.
have hUPLp := (@giusti_8_5_scalar_measure_pullback_ltwo R T T tau (mu P) (mu U)
  (hm P) (hm U) (addrI z) hPush u hu).1.
have hUW := @scalar_ltwo_restrict U u hWU hu.
have hVW := @scalar_ltwo_restrict U v hWU hv.
have hTauUW := @scalar_ltwo_restrict P _ hWP hUPLp.
have hTauVW := @scalar_ltwo_restrict P _ hWP hVP.
have hDtW := @giusti_10_3_weak_derivative_restrict R m W P hW hP hWP 1%N
  (gt_one_coordinate_multiindex j) _ _ hDV.
have hDW := @giusti_10_3_weak_derivative_restrict R m W U hW hU hWU 1%N
  (gt_one_coordinate_multiindex j) _ _ hWeak.
have hp : (1:R) < 2 := ltr1n R 2.
have hNeg := @gt_7_5_weak_derivative_scale R m W hW 2 massW hp hMW0 hMW
  1%N (gt_one_coordinate_multiindex j) (-1) u v hUW hVW hDW.
have hAdd := @weak_derivative_add R m W hW 1%N (gt_one_coordinate_multiindex j)
  _ _ _ _ hDtW hNeg.
have hSub (f : X -> R) : L W f -> L W (fun x => f (tau x)) -> L W (fun x => f (tau x)+(-1)*f x).
  move=> hf hfT.
  exact: (@total_scalar_lp_add R T (mu W) (hm W) (2:R)%:E _ _ hfT
    (@total_scalar_lp_scale R T (mu W) (hm W) (2:R)%:E (-1) f hf)).
have hS (f : X -> R) x : f (tau x)+(-1)*f x=f (tau x)-f x by rewrite mulN1r.
have hF := @hSub u hUW hTauUW.
have hG := @hSub v hVW hTauVW.
have hTotal := @gt_7_5_weak_derivative_scale R m W hW 2 massW hp hMW0 hMW
  1%N (gt_one_coordinate_multiindex j) h^-1 _ _ hF hG hAdd.
have e f : (fun x : T => h^-1*(f (tau x)+(-1)*f x)) = (fun x : T => h^-1*(f (tau x)-f x)).
  by apply: funext=> x; rewrite hS.
have huV := @total_scalar_lp_scale R T (mu W) (hm W) (2:R)%:E h^-1 _ hF.
have hvV := @total_scalar_lp_scale R T (mu W) (hm W) (2:R)%:E h^-1 _ hG.
rewrite (e u) in huV.
rewrite (e v) in hvV.
rewrite (e u) (e v) in hTotal.
exact: (conj huV (conj hvV hTotal)).
Qed.
End WeakDifferenceQuotientGradient.
