(** Gilbarg and Trudinger (2001), (7.45), p. 164.
    Pass the classical ball estimate to weak gradients by the
    interior mollification of §7.6. Both means use the smaller ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormClassOneRestriction NormMetricContinuity Hom HilbertFormCompactness
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanBallVolume
  InnerNormedTopology MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP FiniteMeasureBoundedNorm TotalLoneSummability
  FunctionLatticeSeminormUP TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm.
From GT2001 Require Import SobolevLonePassage WeakDerivative SobolevCoordinateMultiindices SobolevTraceGradientApproximation
  Mollification LocalMollification MollificationGradientConvergence PotentialMorreyMollification
  SobolevClassicalGradient PoincareNorm.
From GT2001 Require Import PotentialMeanPoincareLocal PoincareMeanCentering.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakInterior.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variables (c : T) (p s r : R).
Local Notation B a := [set x : T | NX (x-c) < a].
Local Notation mu a := (measure_restrict Leb (B a)).
Local Notation hM a := (measure_restrict_is_measure hLeb (B a)).
Local Notation L a f := (total_scalar_lp (mu a) p%:E f).
Local Notation N f := (finite_total_scalar_lp_norm (mu s) p%:E f).
Local Notation hU := (@gt_ball_norm_domain_interior R n c r).
Local Notation mass := (@euclidean_unit_ball_volume R n * s^+n).
Local Notation Int f a := (is_measure_integral (mu s) (real_total_integrand f) a%:E).
Variables (f : X -> R) (w : 'I_n -> X -> R).
Local Notation W x := ([ffun j => w j x] : X).
Local Notation K := [set x : XT | NX (x-c) <= s].
Local Notation err u := (fun x => f x-u x).
Local Notation centred u a := (fun x => u x-a/mass).
Local Notation Wlen := (fun x => NX (W x)).

(** Source for [gt_7_45_weak_interior_ball_mean_poincare]:
    GT, (7.45), after restricting to a strictly smaller concentric
    ball. The Sobolev input supplies the actual weak gradient. *)
Theorem gt_7_45_weak_interior_ball_mean_poincare :
  (0 < n)%N -> 1 < p -> 0 < s < r ->
  L r f ->
  (forall j, L r (w j) /\ @has_weak_derivative R n (B r) hU 1%N
    (gt_one_coordinate_multiindex j) f (w j)) ->
  L s Wlen ->
  exists a : R, Int f a /\ L s (centred f a) /\
    N (centred f a) <= (2:R)^+n*s*N Wlen.
Proof.
move=> hn hp /andP [hs hsr] hf hw hW.
pose radius := (r-s)/4.
have hRadius : 0 < radius by rewrite /radius divr_gt0 ?ltr0n ?subr_gt0.
have hInner : s+radius < r by rewrite /radius; lra.
have hMid : (s+r)/2+radius < r by rewrite /radius; lra.
have hVO := @gt_ball_concentric_interior_margin R n c s r radius hInner.
have hAM := @gt_ball_lebesgue_measurable R n c s.
have hUM := @gt_ball_lebesgue_measurable R n c r.
have [g [J [hClass hNear]]] := @gt_7_6_mollification_gradient_converges_mixed R n
  (B r) hU hUM (B s) p radius hAM hRadius hVO f w p hn hp hp hf hw.
have hMass : 0 < mass by rewrite mulr_gt0 ?exprn_gt0 //; exact: (euclidean_unit_ball_volumeE R n).2.
have hMassE : (mu s) setT = mass%:E.
  rewrite /measure_restrict setIT.
  have e : B s = [set y : T | `|y-c| < s].
    by apply/seteqP; split=> z /=; rewrite inner_norm_topologyE.
  by rewrite e; exact: euclidean_ball_measure.
have hLf := (@gt_ball_lp_restriction R n c p s r f (ltW hp) (ltW hsr) hf).1.
have hLone := @gt_7_5_finite_mass_lone R T (mu s) (hM s) p hp mass f (ltW hMass) hMassE hLf.
have [a hA] := @total_lone_summable_real R T (mu s) (hM s) f hLone.
have hZero : Int (fun _ : T => 0) 0.
  have h := @finite_measure_constant_integral R T (mu s) (hM s) mass 0 hMassE.
  rewrite mul0r in h.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite real_total_integrand_graph.
have hErr0 : L s (fun x => f x-0).
  have e : (fun x : X => f x-0) = f by apply: funext=> x; rewrite subr0.
  by rewrite e.
have hF := (@gt_7_45_centered_error R T (mu s) (hM s) mass p hMass hMassE (ltW hp)
  f (fun _ => 0) a 0 hErr0 hA hZero).1.
have hF' : L s (centred f a).
  have e : (fun x : T => (f x-a/mass)-(0-0/mass)) = centred f a.
    by apply: funext=> x; rewrite mul0r !subr0.
  by rewrite e in hF.
have hC : 0 <= (2:R)^+n*s by apply: mulr_ge0 (exprn_ge0 _ (ler0n R 2)) (ltW hs).
exists a; split; first exact hA.
split; first exact hF'.
refine (@gt_7_44_norm_of_test_approximation R T (mu s) (hM s) p
  ((2:R)^+n*s) (centred f a) Wlen hC hF' hW _).
move=> epsilon he.
have epos : 0 < epsilon/4 by rewrite divr_gt0 ?ltr0n.
have [d [hd hD]] := hNear (epsilon/4) epos.
pose t := Num.min d radius/2.
have ht : 0 < t by rewrite /t divr_gt0 ?lt_min ?hd ?hRadius ?ltr0n.
have ht' : t < Num.min d radius.
  have hMin : 0 < Num.min d radius by rewrite lt_min hd hRadius.
  rewrite /t; lra.
move: ht'; rewrite lt_min=> /andP [htd htR].
have hDom := @gt_ball_concentric_interior_margin R n c ((s+r)/2) r t.
have hSub : B ((s+r)/2) `<=` @gt_7_3_interior_domain R n (B r) t.
  apply: hDom; lra.
have hOn := @norm_class_one_field_open_restriction R X R^o NX NS
  (@gt_7_3_interior_domain R n (B r) t) (B ((s+r)/2)) (g t) (J t) hSub
  (@gt_ball_norm_domain_interior R n c ((s+r)/2)) (hClass t ht).
have hCloseBall : K `<=` B ((s+r)/2).
  move=> x hx; apply: le_lt_trans hx _; lra.
have [b [hB [hG [hGrad hBound]]]] :=
  @gt_7_45_local_class_one_ball_mean_poincare R n p s c
    (B ((s+r)/2)) (@gt_ball_norm_domain_interior R n c ((s+r)/2))
    (g t) (J t) hn (ltW hp) hs hCloseBall hOn.
have [hErr [hErrGrad _]] := hD t ht htd.
pose P x := NX (@gt_classical_gradient R n (J t) x).
have hUG : L s (err (g t)).
  have hOpp := @total_scalar_lp_scale R T (mu s) (hM s) p%:E (-1) _ hErr.1.
  have e : (fun x => -1*(g t x-f x)) = err (g t) by apply: funext=> x; rewrite mulN1r opprB.
  by rewrite e in hOpp.
have hUGnorm : N (err (g t)) < epsilon/4.
  have e : err (g t) = (fun x => -1*(g t x-f x)) by apply: funext=> x; rewrite mulN1r opprB.
  rewrite e.
  have h := function_seminorm_scale (@finite_total_scalar_lp_norm_laws R T (mu s) (hM s) p%:E)
    (-1) hErr.1.
  rewrite h normrN normr1 mul1r; exact hErr.2.
have hDiff := @total_scalar_lp_subtract R T (mu s) (hM s) p%:E P Wlen hGrad hW.
have hGradNorm : N (fun x => P x-Wlen x) < epsilon/4.
  apply: le_lt_trans _ hErrGrad.2.
  apply: (@finite_total_scalar_lp_norm_order R T (mu s) (hM s) p%:E _ _ hDiff hErrGrad.1)=> x.
  rewrite (ger0_norm (inner_norm_nonnegative hX (@gt_classical_gradient R n (J t) x-W x))).
  exact: (@real_norm_change_bound R X NX GX (@gt_classical_gradient R n (J t) x) (W x)).
have hCent := (@gt_7_45_centered_error R T (mu s) (hM s) mass p hMass hMassE (ltW hp)
  f (g t) a b hUG hA hB).2.
exists (centred (g t) b), P; split; first exact hG.
split; first exact hGrad.
split; first exact hBound.
split.
- apply: le_lt_trans hCent _; lra.
apply: lt_trans hGradNorm _; lra.
Qed.
End WeakInterior.
