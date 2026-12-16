(** Menne (2013), Lemma 3.6, p. 725. Use the same gradient
    quotient on a finite cover of each strict interior ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLebesgueDimensions FiniteCoordinates
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  RestrictedApproximateTangent TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  SobolevQuotientIntegration PotentialMorreyMollification MollificationLpRestriction.
From Simon1997 Require Import BallCover.
From Menne2013 Require Import InteriorLpCoverAssembly FixedBallWeakDerivativeFromQuotients.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StrictBallWeakDerivative.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation N W p := (finite_total_scalar_lp_norm (mu W) p%:E).
Local Notation Q d h f := (@gt_7_24_difference_quotient R m (ex d) h f).

Theorem menne_3_6_strict_ball_weak_derivative_from_local_quotients
    (a : T) (r s p : R) (f : X -> R) (d : 'I_m) :
  0 < s -> s < r -> 2 <= p -> L (B a s) (2:R) f ->
  (forall h, 0 < h -> h < r-s -> L (B a s) (2:R) (Q d h f)) ->
  (forall b rho, 0 < rho -> B b rho `<=` B a r ->
    exists K, 0 <= K /\
    forall h, 0 < h -> h < rho/2 ->
      L (B b (rho/4)) p (Q d h f) /\ N (B b (rho/4)) p (Q d h f) <= K) ->
  exists w : X -> R, L (B a s) p w /\
    has_weak_derivative (hB a s) (gt_one_coordinate_multiindex d) f w.
Proof.
move=> hs hsr hp hf h2 hLocal.
have hr := lt_trans hs hsr.
have hp1 := le_trans (ler1n R 2) hp.
pose rho := r-s.
pose alpha := s/r.
pose beta := rho/4/r.
have hAlpha : 0 < alpha < 1.
  by apply/andP; split; rewrite /alpha ?divr_gt0 // ltr_pdivrMr ?mul1r.
have hRho : 0 < rho by rewrite /rho subr_gt0.
have hBeta : 0 < beta by rewrite /beta !divr_gt0 ?ltr0n.
have [J hCover] := @simon_4_uniform_ball_cover R m alpha beta hAlpha hBeta.
have [b [hOuter hCov]] := hCover a r hr.
have eRho : (1-alpha)*r=rho by rewrite /alpha /rho mulrBl mul1r divfK ?gt_eqF.
have eAlpha : alpha*r=s by rewrite /alpha divfK ?gt_eqF.
have eBeta : beta*r=rho/4 by rewrite /beta divfK ?gt_eqF.
rewrite eRho in hOuter.
rewrite eAlpha eBeta in hCov.
have [K hK] := choice (fun j : J => hLocal (b j) rho hRho (hOuter j)).
pose A := B a s.
pose D j := B (b j) (rho/4).
have hM j := @gt_ball_lebesgue_measurable R m (b j) (rho/4).
have hAM := @gt_ball_lebesgue_measurable R m a s.
have hMeas j : measure_measurable (mu A) (D j) :=
  @measure_restrict_measurable R T Leb A (D j) (hM j).
have hCovAE : measure_almost_everywhere (mu A) (\bigcup_j D j).
  apply: (@measure_almost_everywhere_mono R T (mu A) (hm A) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb A))=> x hx.
  exact (hCov x hx).
have hBound : 0 <= \sum_j K j by apply: sumr_ge0=> j _; exact: (hK j).1.
have hStep : 0 < rho/2 by rewrite divr_gt0 ?ltr0n.
have hObtain := @menne_3_6_fixed_ball_weak_derivative_from_quotients R m a
  s (rho/2) p (\sum_j K j) f d hs hStep hp hBound hf.
have hQ h : 0 < h -> h < rho/2 ->
    L A (2:R) (Q d h f) /\ L A p (Q d h f) /\ N A p (Q d h f) <= \sum_j K j.
  move=> hh hhR.
  have hL2 := h2 h hh ltac:(rewrite /rho in hhR; lra).
  have hL j : L (A `&` D j) p (Q d h f) /\
      N (A `&` D j) p (Q d h f) <= K j.
    have hPiece := (hK j).2 _ hh hhR.
    have hA' := @measure_restrict_measurable R T Leb (D j) A hAM.
    have [hP hN] := @gt_7_2_restriction_lp_bound R T (mu (D j)) (hm (D j)) p hp1 A hA' _ hPiece.1.
    rewrite measure_restrict_intersection in hP hN.
    have e : D j `&` A=A `&` D j by exact: setIC.
    rewrite e in hP hN.
    by split; [exact hP|exact: le_trans hN hPiece.2].
  have hEq j : measure_restrict (mu A) (D j)=mu (A `&` D j).
    by rewrite measure_restrict_intersection setIC.
  have hPieces j : total_scalar_lp (measure_restrict (mu A) (D j)) p%:E (Q d h f).
    by rewrite hEq; exact: (hL j).1.
  have [hP hN] := @menne_3_6_lp_assemble_finite_cover R T (mu A) (hm A) p hp1 J D
    (Q d h f) hL2.2.1 hMeas hCovAE hPieces.
  split; first exact hL2.
  split; first exact hP.
  apply: le_trans hN _.
  by apply: ler_sum=> j _; rewrite hEq; exact: (hL j).2.
have [w [hW [_ hDer]]] := hObtain hQ.
by exists w.
Qed.
End StrictBallWeakDerivative.
