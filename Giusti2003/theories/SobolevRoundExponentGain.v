(** Giusti (2003), section 3.4, Theorem 3.10, subcritical case.
    Apply (3.17) after multiplying by the fixed interior cutoff.
    Its value is one on the smaller ball, which gives the estimate
    there for the original weakly differentiable function. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm InnerMetric RealNormUP NormMetric Hom
  MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import SobolevClassicalGradient WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryMollificationRestriction SobolevRoundCutoff
  SobolevCompactMollification SobolevSubcriticalLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevRoundExponentGain.
Variables (R : realType) (n : nat).
Local Notation m := (n.+2).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation B t := [set x : E | NX x < t].
Local Notation mu t := (measure_restrict Leb (B t)).
Local Notation hM t := (@giusti_10_3_round_patch_measurable R n.+1 t).
Local Notation hB t := (@giusti_10_3_round_patch_interior R n.+1 t).
Local Notation L gamma p f := (total_scalar_lp gamma p%:E f).
Local Notation N gamma p f := (finite_total_scalar_lp_norm gamma p%:E f).
Variables (rho r : R).
Hypothesis hR : rho < r.

Theorem giusti_3_10_round_subcritical :
  exists b : R, 0 <= b /\ forall p, 1 < p -> p < m%:R ->
    let q := (m%:R : R) * p / (m%:R-p) in
    let C := (m%:R : R) * (p-1) / (m%:R-p)+1 in
    forall (u : X -> R^o) (w : 'I_m -> X -> R),
      L (mu r) p u ->
      (forall i, L (mu r) p (w i) /\ has_weak_derivative (hB r) (gt_one_coordinate_multiindex i) u (w i)) ->
      let W := (fun x : X => ([ffun i => w i x] : X)) in
      L (mu rho) q u /\ N (mu rho) q u <= C*(N (mu r) p (fun x => NX (W x))+b*N (mu r) p u).
Proof.
pose s := (rho+r) / 2.
have hrs : rho < s.
  have e : rho*(2:R)=rho+rho by ring.
  by rewrite /s ltr_pdivlMr ?ltr0n // e ltrD2l.
have hsr : s < r.
  have e : r*(2:R)=r+r by ring.
  by rewrite /s ltr_pdivrMr ?ltr0n // e ltrD2r.
have [eta [J [K [b [hEta [hK [hKS [hIn [hEtaB [hOff [hb [hJB _]]]]]]]]]]]] :=
  @giusti_3_10_round_cutoff R n.+1 rho s hrs.
have [hd hMargin] := @giusti_3_10_round_ball_margin R n.+1 s r hsr.
exists b; split=> // p hp hpm q C u w hu hw W.
have h := @giusti_3_10_compact_gradient_sequence R m (B r) (B s) K p ((r-s) / 2) b eta J
  (hB r) (hM r) (hM s) hK hKS hMargin hd hp erefl hEta hEtaB hOff hb hJB u w hu hw.
pose u0 x := eta x*u x.
pose W0 x := eta x*:W x+u x*:(@gt_classical_gradient R m J x).
have [hu0 [hW0 [hGB [v [D [hV [hLp [hUL hGL]]]]]]]] := h.
have [hL hLpB] := @giusti_3_9_subcritical_limit R n p K u0 W0 hp hpm hK
  v D (fun j => (hV j).1) (fun j => (hV j).2) hu0 hW0 hLp hUL hGL.
have hOne x : B rho x -> u0 x=u x by move=> hx; rewrite /u0 (hIn x hx).1 mul1r.
have hq : 1 <= q.
  have hd0 : 0 < (m%:R-p : R) by rewrite subr_gt0.
  have hp0 : 0 < p := lt_trans ltr01 hp.
  apply: le_trans (ltW hp) _.
  rewrite /q ler_pdivlMr // -mulrC (ler_pM2r hp0).
  have e : (m%:R : R)-(m%:R-p)=p by ring.
  by rewrite -subr_ge0 e; exact: ltW hp0.
have [hUR hB0] := @giusti_3_6_mollification_restriction_bound R E Leb hm q hq (B rho) (hM rho) u0 u hL hOne.
split=> //; apply: le_trans hB0 (le_trans hLpB _).
have hpB : 0 <= p-1 by rewrite subr_ge0; exact: ltW hp.
have hmB : 0 <= (m%:R-p : R) by rewrite subr_ge0; exact: ltW hpm.
have hC : 0 <= C := addr_ge0 (divr_ge0 (mulr_ge0 (ler0n R m) hpB) hmB) ler01.
exact: (@ler_wpM2l R C hC _ _ hGB).
Qed.
End SobolevRoundExponentGain.
