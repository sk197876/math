(** Gilbarg and Trudinger (2001), (7.45), p. 164.
    Pass the first-exponent ball estimate to quadratic weak
    gradients using the interior approximation from §7.6. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormClassOneRestriction NormMetricContinuity Hom HilbertFormCompactness
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanBallVolume
  InnerNormedTopology MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP FiniteMeasureBoundedNorm TotalLoneSummability ConjugateExponents RealPower
  FunctionLatticeSeminormUP TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm.
From GT2001 Require Import SobolevLonePassage WeakDerivative SobolevCoordinateMultiindices SobolevTraceGradientApproximation
  Mollification LocalMollification MollificationGradientConvergence PotentialMorreyMollification
  SobolevClassicalGradient PoincareNorm.
From GT2001 Require Import PotentialMeanPoincareLocal PoincareMeanCentering PotentialLpHolder SobolevGradientLength.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakInteriorLone.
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
Variables (c : T) (s r : R).
Local Notation B a := [set x : T | NX (x-c) < a].
Local Notation mu a := (measure_restrict Leb (B a)).
Local Notation hM a := (measure_restrict_is_measure hLeb (B a)).
Local Notation L a p f := (total_scalar_lp (mu a) p%:E f).
Local Notation N p f := (finite_total_scalar_lp_norm (mu s) p%:E f).
Local Notation hU := (@gt_ball_norm_domain_interior R n c r).
Local Notation mass := (@euclidean_unit_ball_volume R n * s^+n).
Local Notation Int f a := (is_measure_integral (mu s) (real_total_integrand f) a%:E).
Variables (f : X -> R) (w : 'I_n -> X -> R).
Local Notation W x := ([ffun j => w j x] : X).
Local Notation K := [set x : XT | NX (x-c) <= s].
Local Notation err u := (fun x => f x-u x).
Local Notation centred u a := (fun x => u x-a/mass).
Local Notation Wlen := (fun x => NX (W x)).

Theorem gt_7_45_weak_interior_ball_mean_poincare_lone :
  (0 < n)%N -> 0 < s < r ->
  L r (2:R) f ->
  (forall j, L r (2:R) (w j) /\ @has_weak_derivative R n (B r) hU 1%N
    (gt_one_coordinate_multiindex j) f (w j)) ->
  exists a : R, Int f a /\ L s (1:R) (centred f a) /\ L s (1:R) Wlen /\
    N (1:R) (centred f a) <= (2:R)^+n*s*N (1:R) Wlen.
Proof.
move=> hn /andP [hs hsr] hf hw.
pose radius := (r-s)/4.
have hRadius : 0 < radius by rewrite /radius divr_gt0 ?ltr0n ?subr_gt0.
have hInner : s+radius < r by rewrite /radius; lra.
have hMid : (s+r)/2+radius < r by rewrite /radius; lra.
have hVO := @gt_ball_concentric_interior_margin R n c s r radius hInner.
have hAM := @gt_ball_lebesgue_measurable R n c s.
have hUM := @gt_ball_lebesgue_measurable R n c r.
have hTwo : (1:R) < 2 := ltr1n R 2.
have [g [J [hClass hNear]]] := @gt_7_6_mollification_gradient_converges_mixed R n
  (B r) hU hUM (B s) 2 radius hAM hRadius hVO f w 2 hn hTwo hTwo hf hw.
have hMass : 0 < mass by rewrite mulr_gt0 ?exprn_gt0 //; exact: (euclidean_unit_ball_volumeE R n).2.
have hMassE : (mu s) setT = mass%:E.
  rewrite /measure_restrict setIT.
  have e : B s = [set y : T | `|y-c| < s].
    by apply/seteqP; split=> z /=; rewrite inner_norm_topologyE.
  by rewrite e; exact: euclidean_ball_measure.
pose volume := real_power mass (finite_conjugate_exponent (2:R))^-1.
have hVol : 0 <= volume := real_power_nonnegative _ _.
have hEmbed u : L s (2:R) u -> L s (1:R) u /\ N (1:R) u <= volume*N (2:R) u.
  move=> hu.
  have hL := @gt_7_5_finite_mass_lone R T (mu s) (hM s) 2 hTwo mass u (ltW hMass) hMassE hu.
  have [v [hv hvB]] := @gt_7_5_finite_mass_lone_bound R T (mu s) (hM s) 2 hTwo mass u (ltW hMass) hMassE hu.
  have e := @total_lone_norm_from_absolute_integral R T (mu s) (hM s) u v hu.2.1 hv.
  have eN := @finite_total_scalar_lp_norm_exact R T (mu s) (hM s) (1:R)%:E u hL.
  rewrite e in eN.
  split; first exact hL.
  by rewrite (EFin_inj eN); exact: le_trans (ler_norm _) hvB.
have hLf := (@gt_ball_lp_restriction R n c 2 s r f (ler1n R 2) (ltW hsr) hf).1.
have [a hA] := @total_lone_summable_real R T (mu s) (hM s) f (hEmbed f hLf).1.
have hW2 : L s (2:R) Wlen.
  apply: (@gt_sobolev_gradient_length_lp R T n (mu s) (hM s) 2 (ler1n R 2))=> j.
  have e : (fun x : T => [ffun l => w l x] j) = w j by apply: funext=> x; rewrite ffunE.
  by rewrite e; exact: (@gt_ball_lp_restriction R n c 2 s r _ (ler1n R 2) (ltW hsr) (hw j).1).1.
have hW := (hEmbed Wlen hW2).1.
have hZero : Int (fun _ : T => 0) 0.
  have h := @finite_measure_constant_integral R T (mu s) (hM s) mass 0 hMassE.
  rewrite mul0r in h.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite real_total_integrand_graph.
have hErr0 : L s (1:R) (fun x => f x-0).
  have e : (fun x : X => f x-0) = f by apply: funext=> x; rewrite subr0.
  by rewrite e; exact: (hEmbed f hLf).1.
have hF := (@gt_7_45_centered_error R T (mu s) (hM s) mass 1 hMass hMassE (lexx _)
  f (fun _ => 0) a 0 hErr0 hA hZero).1.
have hF' : L s (1:R) (centred f a).
  have e : (fun x : T => (f x-a/mass)-(0-0/mass)) = centred f a.
    by apply: funext=> x; rewrite mul0r !subr0.
  by rewrite e in hF.
have hC : 0 <= (2:R)^+n*s by apply: mulr_ge0 (exprn_ge0 _ (ler0n R 2)) (ltW hs).
exists a; split; first exact hA.
split; first exact hF'.
split; first exact hW.
refine (@gt_7_44_norm_of_test_approximation R T (mu s) (hM s) 1
  ((2:R)^+n*s) (centred f a) Wlen hC hF' hW _).
move=> epsilon he.
pose e0 := epsilon/(4*(1+volume)).
have hDen : 0 < 4*(1+volume) by rewrite mulr_gt0 ?ltr0n //; lra.
have he0 : 0 < e0 by rewrite /e0 divr_gt0.
have hE0 : volume*e0 <= epsilon/4.
  have e : volume*e0=(volume/(1+volume))*(epsilon/4).
    by rewrite /e0 invfM; ring.
  rewrite e; have hF0 : volume/(1+volume) <= 1 by rewrite ler_pdivrMr ?mul1r; lra.
  by have h := ler_wpM2r (divr_ge0 (ltW he) (ler0n R 4)) hF0; rewrite mul1r in h.
have [d [hd hD]] := hNear e0 he0.
pose t := Num.min d radius/2.
have ht : 0 < t by rewrite /t divr_gt0 ?lt_min ?hd ?hRadius ?ltr0n.
have ht' : t < Num.min d radius.
  have hMin : 0 < Num.min d radius by rewrite lt_min hd hRadius.
  rewrite /t; lra.
move: ht'; rewrite lt_min=> /andP [htd htR].
have hSub : B ((s+r)/2) `<=` @gt_7_3_interior_domain R n (B r) t.
  apply: (@gt_ball_concentric_interior_margin R n c ((s+r)/2) r t); lra.
have hOn := @norm_class_one_field_open_restriction R X R^o NX NS
  (@gt_7_3_interior_domain R n (B r) t) (B ((s+r)/2)) (g t) (J t) hSub
  (@gt_ball_norm_domain_interior R n c ((s+r)/2)) (hClass t ht).
have hCloseBall : K `<=` B ((s+r)/2).
  move=> x hx; apply: le_lt_trans hx _; lra.
have [b [hB [hG [hGrad hBound]]]] :=
  @gt_7_45_local_class_one_ball_mean_poincare R n 1 s c
    (B ((s+r)/2)) (@gt_ball_norm_domain_interior R n c ((s+r)/2))
    (g t) (J t) hn (lexx _) hs hCloseBall hOn.
have [hErr [hErrGrad _]] := hD t ht htd.
pose P x := NX (@gt_classical_gradient R n (J t) x).
have hUG2 : L s (2:R) (err (g t)).
  have hOpp := @total_scalar_lp_scale R T (mu s) (hM s) (2:R)%:E (-1) _ hErr.1.
  have e : (fun x => -1*(g t x-f x)) = err (g t) by apply: funext=> x; rewrite mulN1r opprB.
  by rewrite e in hOpp.
have hUGnorm2 : N (2:R) (err (g t)) < e0.
  have e : err (g t) = (fun x => -1*(g t x-f x)) by apply: funext=> x; rewrite mulN1r opprB.
  rewrite e.
  have h := function_seminorm_scale (@finite_total_scalar_lp_norm_laws R T (mu s) (hM s) (2:R)%:E)
    (-1) hErr.1.
  rewrite h normrN normr1 mul1r; exact hErr.2.
have [hUG hUGN] := hEmbed _ hUG2.
have hUGnorm : N (1:R) (err (g t)) <= epsilon/4.
  exact: le_trans hUGN (le_trans (ler_wpM2l hVol (ltW hUGnorm2)) hE0).
have hDiff := @total_scalar_lp_subtract R T (mu s) (hM s) (1:R)%:E P Wlen hGrad hW.
have [hDL1 hDNorm] := hEmbed _ hErrGrad.1.
have hGradNorm : N (1:R) (fun x => P x-Wlen x) <= epsilon/4.
  apply: le_trans _ (le_trans hDNorm (le_trans (ler_wpM2l hVol (ltW hErrGrad.2)) hE0)).
  apply: (@finite_total_scalar_lp_norm_order R T (mu s) (hM s) (1:R)%:E _ _ hDiff hDL1)=> x.
  rewrite (ger0_norm (inner_norm_nonnegative hX (@gt_classical_gradient R n (J t) x-W x))).
  exact: (@real_norm_change_bound R X NX GX (@gt_classical_gradient R n (J t) x) (W x)).
have hCent := (@gt_7_45_centered_error R T (mu s) (hM s) mass 1 hMass hMassE (lexx _)
  f (g t) a b hUG hA hB).2.
exists (centred (g t) b), P; split; first exact hG.
split; first exact hGrad.
split; first exact hBound.
split.
- apply: le_lt_trans hCent _; lra.
apply: le_lt_trans hGradNorm _; lra.
Qed.
End WeakInteriorLone.
