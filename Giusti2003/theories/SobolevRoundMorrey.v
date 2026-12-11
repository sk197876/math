(** Giusti (2003), section 3.4, Theorem 3.10, supercritical case.
    Use (3.18) and (3.19) for the cutoff of the original function
    and restrict the resulting continuous representative to the
    ball on which the cutoff is one. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanBallVolume InnerNorm InnerMetric RealNormUP NormMetric Hom NormClassOneUP
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower.
From GT2001 Require Import SobolevClassicalGradient WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryRoundPatchMeasure.
From Giusti2003 Require Import SobolevRoundCutoff SobolevCompactMollification SobolevMorreyLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevRoundMorrey.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation B t := [set x : E | NX x < t].
Local Notation mu t := (measure_restrict Leb (B t)).
Local Notation hM t := (@giusti_10_3_round_patch_measurable R n t).
Local Notation hB t := (@giusti_10_3_round_patch_interior R n t).
Local Notation L gamma p f := (total_scalar_lp gamma p%:E f).
Local Notation N gamma p f := (finite_total_scalar_lp_norm gamma p%:E f).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variables (rho r : R).
Hypotheses (hRho : 0 <= rho) (hR : rho < r).

Theorem giusti_3_10_round_morrey :
  exists b : R, 0 <= b /\ forall p, m%:R < p ->
    let gamma := 1-m%:R / p in
    let C := (2:R)^+m.+1*real_power omega (-p^-1) / gamma in
    forall (u : X -> R^o) (w : 'I_m -> X -> R),
      L (mu r) p u ->
      (forall i, L (mu r) p (w i) /\ has_weak_derivative (hB r) (gt_one_coordinate_multiindex i) u (w i)) ->
      let W := (fun x : X => ([ffun i => w i x] : X)) in
      let S := N (mu r) p (fun x => NX (W x))+b*N (mu r) p u in
      exists v : X -> R^o,
        measure_almost_everywhere (mu rho) [set x : E | v x=u x] /\
        norm_class_zero NX NS setT v /\
        (forall x, `|v x| <= C*S*real_power (rho+r) gamma) /\
        (forall x y, `|v x-v y| <= C*S*real_power (NX (x-y)) gamma).
Proof.
pose s := (rho+r) / 2.
have hrs : rho < s.
  have e : rho*(2:R)=rho+rho by ring.
  by rewrite /s ltr_pdivlMr ?ltr0n // e ltrD2l.
have hsr : s < r.
  have e : r*(2:R)=r+r by ring.
  by rewrite /s ltr_pdivrMr ?ltr0n // e ltrD2r.
have hs0 : 0 <= 2*s := mulr_ge0 (ler0n R 2) (le_trans hRho (ltW hrs)).
have [eta [J [K [b [hEta [hK [hKS [hIn [hEtaB [hOff [hb [hJB hDiam]]]]]]]]]]]] :=
  @giusti_3_10_round_cutoff R n rho s hrs.
have [hd hMargin] := @giusti_3_10_round_ball_margin R n s r hsr.
exists b; split=> // p hp gamma C u w hu hw W S.
have hp1 : 1 < p by apply: le_lt_trans _ hp; rewrite ler1n.
have h := @giusti_3_10_compact_gradient_sequence R m (B r) (B s) K p ((r-s) / 2) b eta J
  (hB r) (hM r) (hM s) hK hKS hMargin hd hp1 erefl hEta hEtaB hOff hb hJB u w hu hw.
pose u0 x := eta x*u x.
pose W0 x := eta x*:W x+u x*:(@gt_classical_gradient R m J x).
have [hu0 [hW0 [hGB [f [D [hF [hLp [hUL hGL]]]]]]]] := h.
have [v [hAE [hV [_ [hSup hHolder]]]]] :=
  @giusti_3_9_morrey_limit R n p (2*s) K u0 W0 hp hK hs0 hDiam
    f D (fun j => (hF j).1) (fun j => (hF j).2) hu0 hW0 hLp hUL hGL.
have hOne x : B rho x -> u0 x=u x by move=> hx; rewrite /u0 (hIn x hx).1 mul1r.
have hAe := @measure_restrict_almost_everywhere R E Leb hm (B rho) _ hAE.
have hRe := @measure_restrict_almost_everywhere_set R E Leb hm (B rho).
have hBoth := @measure_almost_everywhere_and R E (mu rho) (measure_restrict_is_measure hm (B rho))
  _ _ hAe hRe.
exists v; split.
- apply: (@measure_almost_everywhere_mono R E (mu rho) (measure_restrict_is_measure hm (B rho)) _ _ _ hBoth).
  by move=> x [hx hB0]; transitivity (u0 x); [exact: hx|exact: hOne x hB0].
split=> //.
have hGa : 0 < gamma by rewrite /gamma subr_gt0 ltr_pdivrMr ?mul1r //; exact: lt_trans ltr01 hp1.
have hC : 0 <= C := divr_ge0 (mulr_ge0 (exprn_ge0 _ (ler0n R 2)) (real_power_nonnegative _ _)) (ltW hGa).
have hsEq : 2*s=rho+r by rewrite /s mulrC divfK // pnatr_eq0.
have hN : C*N Leb p (fun x => NX (W0 x)) <= C*S := @ler_wpM2l R C hC _ _ hGB.
split.
- move=> x; rewrite -hsEq.
  exact: le_trans (hSup x) (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ hN).
move=> x y.
exact: le_trans (hHolder x y) (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ hN).
Qed.
End SobolevRoundMorrey.
