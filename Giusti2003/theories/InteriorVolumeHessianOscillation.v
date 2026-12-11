(** Giusti (2003), section 10.2, proof of (10.38)–(10.39).
    In the homogeneous comparison, the actual weak Hessian is
    the difference of the original and zero-trace Hessians.
    Identify it with the derivatives of the harmonic map. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormInequalities InnerNormedTopology Hom
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP
  SymmetricForms EllipticSystemForms CurrentMapDifferential
  ClassOneWeakHarmonic EllipticInwardBalls ConstantEllipticHarmonic EllipticHessian EllipticDirectionalDerivative CoveringFamilyUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import InteriorHarmonicWeakHessian BoundaryWeakComparisonSubtraction.
From Federer Require Import EuclideanRankOneInner SymmetricOperatorNorm TotalScalarLpUP
  RealNormUP HilbertFormCompactness MeasureIntegralGraphEquivalence EllipticLegendreSufficiency
  InnerNormedTopology NormDifferentialUP.
From Giusti2003 Require Import InteriorVolumeHessianComparison InteriorDirichletVolumeSolution DirichletGradientAssembly
  InteriorBallHomothety.
From Federer Require Import RestrictedAlmostEverywhere RestrictedFunctionMeasurability MeasureIntegralAlmostEquality FiniteBorelProductRestriction
  RadialHolderExtensionPolar EuclideanRankOneInner FiniteNormMetricPolish.
From Giusti2003 Require Import BoundaryHessianCentredComparison BoundaryHessianDifferenceMoments BoundaryActualTraceErrors.
From Giusti2003 Require Import InteriorVolumeHessianSplit InteriorHarmonicHessianBounds
  InteriorHessianComparisonMoments InteriorHessianMomentRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorVolumeHessianOscillation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation U z r := (metric_open_ball z r).
Local Notation hU z r := (@elliptic_euclidean_ball_interior R m z r).
Local Notation mu z r := (measure_restrict Leb (U z r)).
Local Notation hm z r := (measure_restrict_is_measure hLeb (U z r)).
Local Notation I z r g a := (is_measure_integral (mu z r) (real_total_integrand g) a%:E).
Local Notation M z r T f := (is_measure_measurable_function (mu z r) (partial_function_total (f : E -> T))).
Local Notation MY z r f a := (M z r YT f /\ I z r (fun x => (NY (f x))^+2) a).
Local Notation MH z r f a := (M z r HT f /\ I z r (fun x => (NH (f x))^+2) a).
Local Notation D z r f := (@current_map_differential R m k (U z r) f).
Local Notation e := (@coordinate_basis R m).
Local Notation wd z r f i g := (@has_weak_derivative R m (U z r) (hU z r) 1%N
  (gt_one_coordinate_multiindex i) f g).
Local Notation Dw z r f i := (@elliptic_directional_derivative R m k (U z r) (e i) f).
Local Notation NX := (inner_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z)).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation col W := (fun i x => build (fun l j => W i l j x)).
Local Notation transpose W := (fun i l => W l i).
Local Notation sq G := (fun x => \sum_(i < m) (NH (G i x))^+2).
Local Notation column f := (fun x => (NH (f x))^+2).
Local Notation shift P L := (fun i x => P i x-L i).
Variable A : S_m H R^o 2.
Variables c M0 : R.
Hypotheses (hc : 0 < c) (hM0 : 0 <= M0) (hA : (op A <= M0%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).
Local Notation a := (elliptic_form_value A).

Theorem giusti_10_39_interior_volume_hessian_oscillation :
  exists K, 0 <= K /\ forall (z : E) r t, 0 < r -> 0 < t -> t <= r ->
  forall (u g : X -> Y) (F : X -> H) (W : 'I_m -> 'I_m -> 'I_k -> X -> R) a0 b0 g0,
    MY z r u a0 -> MH z r F b0 -> MY z r g g0 ->
    (forall i j, wd z r (fun x => u x j) i (fun x => F x (e i) j)) ->
    (forall i l j, wd z r (fun x => F x (e l) j) i (W i l j)) ->
    (forall phi, is_elliptic_system_test (U z r) phi -> exists v : R,
      I z r (fun x => a (F x) (D z r phi x)) v /\ I z r (fun x => dotY (g x) (phi x)) v) ->
  let P := col (transpose W) in
  (forall i, M z r HT (P i)) ->
  forall (L : 'I_m -> H) b,
    I z r (sq (shift P L)) b ->
    exists (L0 : 'I_m -> H) q,
      I z t (sq (shift P L0)) q /\ q <= K*((t/r)^+m.+2*b+g0).
Proof.
have [C [hC hSplit]] := @giusti_10_38_interior_volume_hessian_split R n k A c M0 hc hM0 hA hRank.
pose M1 := M0+c.
have hcM : c <= M1 by rewrite /M1 lerDr.
have hM : (op A <= M1%:E)%E.
  apply: le_trans hA _.
  by rewrite lee_fin /M1 lerDl ltW.
have hStrong := @elliptic_legendre_hadamard_sufficiency R m k A c hc hRank.
have [E0 [hE hOsc]] := @giusti_10_31_interior_harmonic_hessian_oscillation_uniform R m k A c M1 hcM hM hStrong.
pose K := 4*E0+(4*E0+2)*C.
have hK0 : 0 <= 4*E0 := mulr_ge0 (ler0n R 4) hE.
have hK1 : 0 <= (4*E0+2)*C := mulr_ge0 (addr_ge0 hK0 (ler0n R 2)) hC.
exists K; split; first exact (addr_ge0 hK0 hK1).
move=> z r t hr ht htR u g F W a0 b0 g0 hu hF hg hDu hD2 hWeak P hP L b hb.
have [v [Z [d [hV [hZ [hd [/andP[hd0 hdC] hE0]]]]]]] :=
  @hSplit z r hr u g F W a0 b0 g0 hu hF hg hDu hD2 hWeak.
pose V i x := P i x-Z i x.
pose Hv i := D z r (Dw z r v i).
have hZ0 i : M z r HT (Z i) by have [q hq] := hZ i; exact: hq.1.
have hE1 : measure_almost_everywhere (mu z r) [set x : E | forall i, Hv i x=V i x] := hE0.
have [q [hq hQ]] := @giusti_10_39_shifted_hessian_difference_moment R E m k (mu z r) (hm z r)
  P Z L b d hP hZ0 hb hd.
have hq1 i : I z r (column (fun x => Hv i x-L i)) (q i).
  apply: (@measure_integral_almost_equal R E (mu z r) (hm z r) _ _ _ (hq i).2).
  apply: (@measure_almost_everywhere_mono R E (mu z r) (hm z r) _ _ _ hE1)=> x hx.
  exists ((NH (Hv i x-L i))^+2)%:E; rewrite !real_total_integrand_graph.
  by rewrite (hx i).
have [avg [a [_ [ha /andP[ha0 haA]]]]] := @hOsc (U z r) (hU z r)
  (@elliptic_open_ball_measurable R m z r) v hV z r t q L ht htR (fun x h => h) hq1.
have hSub : U z t `<=` U z r by move=> x hx; exact: lt_le_trans hx htR.
have hMeas := @elliptic_open_ball_measurable R m z t.
have hMP i : M z t HT (P i).
  rewrite -(@measure_restrict_nested_subset R E Leb (U z r) (U z t) hSub).
  exact: (@measurable_function_for_restricted_measure R E HT (mu z r) (hm z r) (U z t) _ (hP i)).
have [vZ [hvZ [hVz hVZ]]] := @giusti_10_38_hessian_moment_restrict R E m k Leb hLeb (U z r) (U z t)
  hSub hMeas Z d hZ0 hd.
have hEt := @almost_everywhere_for_restricted_measure R E (mu z r) (hm z r) (U z t) _ hE1.
rewrite (@measure_restrict_nested_subset R E Leb (U z r) (U z t) hSub) in hEt.
pose L0 i := build (avg i).
have ha1 : I z t (sq (shift V L0)) a.
  apply: (@measure_integral_almost_equal R E (mu z t) (hm z t) _ _ _ ha).
  apply: (@measure_almost_everywhere_mono R E (mu z t) (hm z t) _ _ _ hEt)=> x hx.
  exists ((sq (shift V L0) x)%:E); rewrite !real_total_integrand_graph.
  suff -> : sq (shift Hv L0) x = sq (shift V L0) x by [].
  by apply: eq_bigr=> i _; rewrite (hx i).
have hMV i : M z t HT (V i).
  have hBasis := @Federer.HomCompositionDeterminant.hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
    (@coordinate_basis R k) (@coordinate_basisP R k).
  have hSep := @finite_norm_metric_separable R H NH GH _ _ hBasis.
  exact: (@giusti_10_5_actual_field_difference_measurable R E H _ hH (mu z t) (hm z t)
    hSep (P i) (Z i) (hMP i) (hvZ i).1).
have [q0 [hq0 hQ0]] := @giusti_10_39_shifted_hessian_sum_moment R E m k (mu z t) (hm z t) P V Z L0
  a (\sum_i vZ i) (fun i x => esym (subrK (Z i x) (P i x))) hMP hMV (fun i => (hvZ i).1) ha1 hVz.
exists L0,q0; split; first exact hq0.
apply: le_trans hQ0 _.
apply: le_trans (@ler_wpM2l R 2 (ler0n R 2) _ _ (lerD haA hVZ)) _.
pose f := (t/r)^+m.+2.
have hRatio0 : 0 <= f := exprn_ge0 _ (divr_ge0 (ltW ht) (ltW hr)).
have ht1 : t/r <= 1.
  by rewrite (ler_pdivrMr _ _ hr) mul1r.
have hF1 : f <= 1.
  have h := lerXn2r m.+2 (divr_ge0 (ltW ht) (ltW hr)) (ler01 : (0:R) <= 1) ht1.
  by rewrite expr1n in h.
have hBG f0 : I z r (sq f0) b -> 0 <= b.
  move=> hb0.
  have hN x : 0 <= sq f0 x by apply: sumr_ge0=> i _; exact: sqr_ge0.
  have h := @total_integral_nonnegative R E (mu z r) _ _ (hm z r) hN hb0.
  by rewrite lee_fin in h.
have hb0 := hBG _ hb.
have hg0 := @total_integral_nonnegative R E (mu z r) _ _ (hm z r)
  (fun x => sqr_ge0 (NY (g x))) hg.2.
rewrite lee_fin in hg0.
apply: le_trans (@ler_wpM2l R 2 (ler0n R 2) _ _ (lerD
  (@ler_wpM2l R _ (mulr_ge0 hE hRatio0) _ _ hQ) (lexx _))) _.
have e : 2*(E0*f*(2*(b+d))+d)=4*E0*(f*b)+(4*E0*(f*d)+2*d) by ring.
rewrite e.
have hfd : f*d <= d by have h := @ler_wpM2r R d hd0 _ _ hF1; rewrite mul1r in h.
have hD : 4*E0*(f*d)+2*d <= (4*E0+2)*C*g0.
  apply: le_trans (lerD (@ler_wpM2l R _ hK0 _ _ hfd) (lexx _)) _.
  rewrite -mulrDl -mulrA.
  exact: (@ler_wpM2l R _ (addr_ge0 hK0 (ler0n R 2)) _ _ hdC).
apply: le_trans (lerD (lexx _) hD) _.
have e0 : K*(f*b+g0) = (4*E0*(f*b)+(4*E0+2)*C*g0)+
    (4*E0*g0+(4*E0+2)*C*(f*b)) by rewrite /K; ring.
rewrite e0 lerDl.
exact: addr_ge0 (mulr_ge0 hK0 hg0) (mulr_ge0 hK1 (mulr_ge0 hRatio0 hb0)).
Qed.
End InteriorVolumeHessianOscillation.
