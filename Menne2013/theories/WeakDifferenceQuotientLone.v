(** Menne (2013), Lemma 3.6, p. 725. The L1 estimate for the
    actual difference quotient of a weakly differentiable field.
    Approximate on an interior ball containing the full translated
    segments and pass the exact smooth estimate to the weak field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanBallVolume Hom InnerProductUP
  InnerNorm InnerNormInequalities InnerConvex InnerMetric InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormLinearDomainLaws FiniteCoordinates
  RealMetricBackground LebesgueScalarMeasure CoveringFamilyUP MetricClosedBalls MeasureUP MeasureBasic MeasureRestriction BorelRegularMeasureUP TopologicalBorel
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  TotalScalarLpUP SummableRealFunctionUP.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification.
From Menne2013 Require Import InteriorLoneRestriction InteriorValueLoneBound.
From Menne2013 Require Import InteriorVectorApproximation
  SmoothDifferenceQuotientLone ClassicalQuotientIntegrands DifferenceQuotientLoneStability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakDifferenceQuotientLone.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation J := [set t : RT | t \in `[0,1]].
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Variable a : T.
Local Notation B r := [set x : T | NX (x-a) < r].
Local Notation hB r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu r := (measure_restrict Leb (B r)).
Local Notation hm r := (measure_restrict_is_measure hLeb (B r)).
Local Notation I r f c := (is_measure_integral (mu r) (real_total_integrand f) c%:E).
Local Notation L2 r := (total_scalar_lp (mu r) (2:R)%:E).

Theorem menne_3_6_weak_quotient_lone_bound_inner (r t h : R) (z : X)
    (u : X -> Y) (F : X -> H) b c :
  (0 < m)%N -> 0 < t -> 0 < h -> NX z <= h -> t+NX z < r ->
  (forall j, L2 r (fun x => u x j)) ->
  (forall i j, L2 r (fun x => F x (ex i) j) /\
    has_weak_derivative (hB r) (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (ex i) j)) ->
  I r (fun x => NH (F x)) b ->
  I t (fun x => NY (h^-1*:(u (x+z)-u x))) c ->
  c <= b.
Proof.
move=> hm0 ht hh hz htr hu hF hb hc.
pose s := (t+NX z+r)/2.
have hz0 := inner_norm_nonnegative hX z.
have hts : t < s by rewrite /s; lra.
have hs : 0 < s := lt_trans ht hts.
have hs1 : t+NX z < s by rewrite /s; lra.
have hsr : s < r by rewrite /s; lra.
have hM := @gt_ball_lebesgue_measurable R m a t.
have hSM := @gt_ball_lebesgue_measurable R m a s.
have hSub : B t `<=` B s by move=> x hx; exact: lt_trans hx hts.
have hRS : B s `<=` B r by move=> x hx; exact: lt_trans hx hsr.
have hPath d : J d -> forall x, B t x -> B s (x+d*:z).
  move=> hd x hx.
  have /andP [hd0 hd1] : 0 <= d <= 1 by move: hd; rewrite /= in_itv /=.
  change (NX ((x+d*:z)-a) < s).
  rewrite addrAC.
  apply: le_lt_trans (inner_norm_triangle hX (x-a) (d*:z)) _.
  rewrite inner_normZ (ger0_norm hd0).
  have hBnd := ler_wpM2r hz0 hd1; rewrite mul1r in hBnd.
  change (is_true (NX (x-a) < t)) in hx; lra.
have hWB : borel_set (B t).
  apply: open_borel_set.
  have e : B t = [set x : T | mdist a x < t].
    by apply/seteqP; split=> x /=; rewrite inner_metric_distanceE -opprB inner_normN.
  by rewrite e; exact: metric_open_ball_open.
pose mass w := @euclidean_unit_ball_volume R m*w^+m.
have hMass w : 0 < w -> mu w setT=(mass w)%:E.
  move=> hw; rewrite /measure_restrict setIT.
  have e : B w = [set x : T | `|x-a| < w] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
have hWF : (mu t setT < +oo)%E by rewrite hMass ?ltry.
have hConv := @norm_open_ball_convex R X NX (inner_norm_real_norm hX) a s.
have hMass0 : 0 <= mass s := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hs)).
have [br [hbr /andP[_ hbrB]]] := @menne_3_4_nonnegative_moment_restrict R T Leb hLeb (B r) (B s)
  (fun x => NH (F x)) b hRS hSM (fun _ => inner_norm_nonnegative hH _) hb.
have hInv : 0 <= h^-1 by rewrite invr_ge0 (ltW hh).
pose K := Num.sqrt (mass s)*Num.sqrt (k%:R : R).
have hK0 : 0 <= K by apply: mulr_ge0; exact: sqrtr_ge0.
have hBound tol : 0 < tol -> c <= b+(1+2*h^-1)*K*tol.
  move=> hTol.
  have [v [P [mP [eG [eV hVData]]]]] :=
    @menne_3_4_vector_interior_classical_approximation R m k a s r tol 1 u F hm0 hs hsr hTol (lexx _) hu hF.
  have [hCP [_ [_ [hPM [_ [hP hErrors]]]]]] := hVData.
  have [hGM [hG [hGB [hVM [hV hVB]]]]] := hErrors.
  have [g [hg hgB]] := @menne_3_4_quadratic_value_lone_bound R T H
    (@euclidean_hom_inner_product R m k) hH (mu s) (hm s) P mP (mass s) hMass0 (hMass s hs) hPM hP.
  have [gE [hgE hgEB]] := @menne_3_4_quadratic_value_lone_bound R T H
    (@euclidean_hom_inner_product R m k) hH (mu s) (hm s) (fun x => F x-P x) eG (mass s) hMass0 (hMass s hs) hGM hG.
  have [vE [hvE hvEB]] := @menne_3_4_quadratic_value_lone_bound R T Y
    (@euclidean_inner_product R k) hY (mu s) (hm s) (fun x => v x-u x) eV (mass s) hMass0 (hMass s hs) hVM hV.
  have hgE' : I s (fun x => NH (P x-F x)) gE.
    apply: (measure_integral_graph_equivalent _ hgE)=> x y.
    by rewrite !real_total_integrand_graph -[P x-F x]opprB inner_normN.
  have hGrad := @menne_3_6_length_integral_comparison R m H
    (@euclidean_hom_inner_product R m k) hH (B s) P F g br gE hg hbr hgE'.
  have hSec x : B t x -> exists j,
    is_measure_integral (measure_restrict (@lebesgue_scalar_measure R) J)
      (real_total_integrand (fun d => NH (P (x+d*:z)))) j%:E.
    move=> hx.
    exact: (@menne_3_6_classical_gradient_length_segment R m k (B s) v P hCP z x
      (fun d hd => hPath d hd x hx)).
  have hProd := @menne_3_6_classical_gradient_length_joint R m k (B s) v P hCP z (B t) hWB hWF hPath.
  have hLen := @menne_3_6_classical_quotient_length_measurable R m k (B s) v P hCP z (B t) hWB hPath h.
  have [d [hd hdB]] := @menne_3_6_smooth_quotient_lone_bound R m k (B t) (B s) hM hConv v P z h g
    hh hz (@menne_3_6_unit_time_mass R) hCP hPath hg
    hSec hProd hLen.
  have hShift x : B t x -> B s (x+z).
    move=> hx.
    have ht1 : J 1 by rewrite /= in_itv /= ler01 lexx.
    by move: (hPath 1 ht1 x hx); rewrite scale1r.
  have hStable := @menne_3_6_quotient_lone_stability R m Y (@euclidean_inner_product R k) hY
    (B t) (B s) z u v h c d vE hh hM hSub
    hShift hc hd hvE.
  have hSqrt x : x <= k%:R*tol^+2 -> Num.sqrt (mass s)*Num.sqrt x <= K*tol.
    move=> hx; rewrite /K -mulrA.
    apply: (ler_wpM2l (sqrtr_ge0 _)).
    apply: le_trans (ler_wsqrtr hx) _.
    by rewrite (@sqrtrM R (k%:R) (tol^+2) (ler0n R k)) sqrtr_sqr (ger0_norm (ltW hTol)).
  have hGCap := le_trans hgEB (hSqrt _ hGB).
  have hVCap := le_trans hvEB (hSqrt _ hVB).
  have hMul := ler_wpM2l (mulr_ge0 (ler0n R 2) hInv) hVCap.
  lra.
pose A := (1+2*h^-1)*K.
have hA0 : 0 <= A.
  apply: mulr_ge0; last exact hK0.
  exact: addr_ge0 ler01 (mulr_ge0 (ler0n R 2) hInv).
apply/ler_addgt0Pr=> e he.
pose D := A+1.
have hD : 0 < D by rewrite /D addrC; lra.
pose tol := e/D.
have hTol : 0 < tol by rewrite /tol divr_gt0.
have hAd : A <= D by rewrite /D lerDl ler01.
apply: le_trans (hBound tol hTol) _.
apply: lerD; first exact: lexx.
apply: le_trans (ler_wpM2r (ltW hTol) hAd) _.
by rewrite /tol mulrCA mulfV ?mulr1 ?gt_eqF.
Qed.
End WeakDifferenceQuotientLone.
