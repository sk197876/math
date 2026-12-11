(** Federer (1969), 4.2.26, p. 424. A uniform Lipschitz
    bound gives a common modular flat estimate for the
    smooth chart comparisons of 4.1.15, p. 372. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet CurrentSpaces FlatCurrentsUP
  IntegralCurrentClassesUP LipschitzUP LipschitzBasic
  LipschitzConstantSealed CurrentLipschitzCompactImage
  CurrentLipschitzFlatCoefficient CurrentFlatLipschitzPushforwardSealed
  FlatChainsModNuCongruence FlatChainsModNuSize FlatChainsModNuPushforward.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryChartPushFlatBound.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Flat := (@is_flat_current R h2 n m Full hFull).
Local Notation IF K :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull m K).
Local Notation Fnu K := (@nu_flat_size R h2 n Full hFull K nu m).
Local Notation car := smooth_compact_carrier.
Local Notation Index := (smooth_compact_set hNX Full).
Variable f : X -> X.
Hypothesis hF : @is_locally_metric_lipschitz R XT XT Full f.
Local Notation img := (fun (x : X) (_ : True) => Logic.I).
Local Notation Push := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  Full Full hFull hFull f img hF).

(** Source for [nu_boundary_chart_push_flat_bound]: the flat
    estimate of Federer 4.2.26, p. 424, with any global
    Lipschitz bound L at least one, in a compact containing
    the image of the source compact. *)
Lemma nu_boundary_chart_push_flat_bound (K D : Index)
    (T S : C) (hT : Flat T) (hS : Flat S) (L : R) :
  1 <= L -> @is_metric_lipschitz_bound R XT XT Full f L ->
  (forall x, car K x -> car D (f x)) -> IF K (T - S) ->
  (Fnu D (Push T hT - Push S hS) <= (L ^+ m.+1)%:E * Fnu K (T - S))%E.
Proof.
move=> hL hLip hD hK.
have hDF := nu_flat_if_flat hK.
have hLipK : @is_metric_lipschitz_bound R XT XT (car K) f L.
  split; first exact hLip.1.
  move=> x y _ _; exact: hLip.2 x y Logic.I Logic.I.
have hLipEx : @is_metric_lipschitz R XT XT (car K) f.
  exists L; split=> //; exact: (lt_le_trans ltr01 hL).
pose a := LipschitzConstant.value hLipEx.
have hA := LipschitzConstant.laws hLipEx.
have ha : 0 <= a := (least_metric_lipschitz_bound hA).1.
have haL : a <= L := least_metric_lipschitz_minimal hA hLipK.
pose J := @current_lipschitz_compact_image R n n Full Full hFull f img hF K.
have hJD : car J `<=` car D.
  rewrite current_lipschitz_compact_image_carrier.
  by move=> y [x hx <-]; exact: hD.
have hEst := @federer_4_2_26_pushforward_bound R h2 n n Full Full
  hFull hFull f img hF K nu m (T - S) hDF a hK hA.
have eP := @nu_flat_push_sub R h2 n n Full Full hFull hFull f img hF
  m T S hT hS hDF.
rewrite eP in hEst.
apply: le_trans (@nu_flat_size_mono R h2 n Full hFull nu J D m _ hJD) _.
apply: le_trans hEst _.
have h0 := @nu_flat_size_nonnegative R h2 n Full hFull K nu m (T - S).
have hL0 : 0 <= L := hLip.1.
have hPow k : a ^+ k <= L ^+ k.
  elim: k => [|k ih]; first by rewrite !expr0.
  rewrite !exprSr.
  apply: le_trans (ler_wpM2r ha ih) _.
  have hk : 0 <= L ^+ k := exprn_ge0 k hL0.
  have hD0 : 0 <= L - a by rewrite subr_ge0.
  have hPos := mulr_ge0 hk hD0.
  by rewrite mulrBr subr_ge0 in hPos.
have hCoef : ((current_lipschitz_flat_coefficient m a)%:E <=
    (L ^+ m.+1)%:E)%E.
  rewrite lee_fin /current_lipschitz_flat_coefficient ge_max.
  apply/andP; split.
  - apply: le_trans (hPow m) _.
    rewrite exprSr -{1}(mulr1 (L ^+ m)).
    have hm : 0 <= L ^+ m := exprn_ge0 m hL0.
    have hD0 : 0 <= L - 1 by rewrite subr_ge0.
    have hPos := mulr_ge0 hm hD0.
    by rewrite mulrBr subr_ge0 in hPos.
  exact: hPow m.+1.
have hMul := lee_wpmul2r h0 hCoef.
exact hMul.
Qed.
End NuBoundaryChartPushFlatBound.
