(** MK2, Lemma 7.6. Combine the exact-radius Hessian bound,
    cutoff Morrey estimate, mean gradient and boundary Lipschitz bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric
  NormRegularity FiniteCoordinates EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  TotalScalarLpUP TotalScalarLpFiniteSeminorm CurrentMapDifferential
  FunctionLatticeSeminormUP RealPower HoStatement.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification.
From MK2 Require Import AreaSmoothHessianQuantitative AreaCutoffAffineComparison
  AreaHalfBallMeanGradient AreaCutoffMorrey AreaQuarterBallEstimate
  AreaFiniteMassNorms AreaHessianRadiusScaling.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FirstApproximationEstimate.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation U r := [set x : T | NX (x-(0:T)) < r].
Local Notation K r := [set x : T | NX x <= r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m (0:T) r).
Local Notation mu s := (measure_restrict Leb (U s)).
Local Notation hm s := (measure_restrict_is_measure hLeb (U s)).
Local Notation L s p := (total_scalar_lp (mu s) p%:E).
Local Notation N s p := (finite_total_scalar_lp_norm (mu s) p%:E).
Local Notation D := (@current_map_differential R m k).
Local Notation J := [the finType of (('I_m * 'I_k) * 'I_m)%type].
Local Notation IJ := [the finType of ('I_m * 'I_k)%type].
Local Notation d2 w := (fun x : T => \sum_(z : J) `|w z.1.1 z.1.2 z.2 x|).
Local Notation A F i j := (fun x : T => F x (e i) j).
Local Notation Grad F := (fun x : T => NH (F x)).
Local Notation p := (2 * m%:R).
Local Notation P := (@real_power R).
Local Notation omega := (@euclidean_unit_ball_volume R m).

Theorem mk2_7_6_first_approximation_estimate (Caff : R) :
  (0 < m)%N -> 0 <= Caff ->
  exists Gamma0 C0 : R, 0 < Gamma0 /\ 1 <= C0 /\
  forall r (u : X -> Y) (F Fg : X -> H) lambda
    (w : 'I_m -> 'I_k -> 'I_m -> X -> R),
    0 < r -> 0 <= lambda ->
    norm_class_all_orders GX GY (U r) u ->
    measure_almost_everywhere (mu r) [set x : T | D (U r) u x=F x] ->
    (forall i j, L r (2:R) (A F i j)) ->
    L r (2:R) (Grad (D (U r) u)) -> L r (2:R) (Grad Fg) ->
    (forall i j, L r (2:R) (A (D (U r) u) i j)) ->
    N r (2:R) (Grad (D (U r) u)) <= 4 * N r (2:R) (Grad Fg) ->
    measure_almost_everywhere (mu r) [set x : T | NH (Fg x) <= Num.sqrt m%:R * lambda] ->
    (forall i j l, L (r/2) p (w i j l) /\
      has_weak_derivative (hU (r/2)) (gt_one_coordinate_multiindex l) (A F i j) (w i j l)) ->
    N (r/2) p (d2 w) <= Caff * P r (-1/2-m%:R/2) * N r (2:R) (Grad Fg) ->
    let bound := Gamma0 * P r (-(m%:R/2)) * N r (2:R) (Grad Fg) in
    bound <= C0 * lambda /\
    forall (N0 : H -> R) (hN0 : is_real_norm N0),
      (forall z, N0 z <= NH z) ->
      (@ho_scaled_norm R T (real_norm_metric_space hN0) N0 (D (U r) u) (K ((r/4)%R)) r (1/2) <= bound%:E)%E.
Proof.
move=> hm0 hCa.
have hmP : (m%:R:R) < p by rewrite -{1}[m%:R]mul1r ltr_pM2r ?ltr1n ?ltr0n.
have [C [hC hCut]] := @mk2_7_6_cutoff_affine_hessian_bound R m k p hm0 hmP.
have [Delta [hDelta hMorrey]] := @mk2_7_6_morrey_supported_gradient R m k (0:T) p hm0 hmP.
pose A0 := Delta * C * Caff.
pose B0 := 4*#|IJ|%:R/(Num.sqrt (omega * (1/2)^+m)).
pose Gamma0 := 1+(B0+2 * A0).
pose C0 := 1+(Gamma0 * Num.sqrt m%:R * Num.sqrt omega).
have hA0 : 0 <= A0 := mulr_ge0 (mulr_ge0 (ltW hDelta) (ltW hC)) hCa.
have hB0 : 0 <= B0 by rewrite /B0 divr_ge0 ?mulr_ge0 ?ler0n ?sqrtr_ge0.
have hGamma0 : 0 < Gamma0.
  apply: lt_le_trans ltr01 _.
  rewrite /Gamma0 lerDl.
  exact (addr_ge0 hB0 (mulr_ge0 (ler0n R 2) hA0)).
have hC0 : 1 <= C0.
  rewrite /C0 lerDl.
  exact (mulr_ge0 (mulr_ge0 (ltW hGamma0) (sqrtr_ge0 _)) (sqrtr_ge0 _)).
exists Gamma0,C0; split; first exact hGamma0.
split; first exact hC0.
move=> r u F Fg lambda w hr hLambda hu hAE hF hDu hG hDuC hGrad hCap hw hAff bound.
pose d := D (U r) u.
pose E := N r (2:R) (Grad Fg).
have hE : 0 <= E := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (hm r) _) hG.
have [Du [Hu [hClass [hID [hFields [hL [hEntry [hRow hNonneg]]]]]]]] :=
  @mk2_7_6_smooth_half_ball_classical_hessian R m k r p u F w hm0 hmP hr hu hAE hF hw.
have [a [b [V [V2 [hB [_ [hOn [hOff [hV2 [hVO [hV2lp [hVlp hVp]]]]]]]]]]]] :=
  hCut r u Du Hu _ hr hNonneg hu hClass hID hFields hL hEntry hRow.
have hsr : r/2 <= r by lra.
have hLC i j : L (r/2) (2:R) (A d i j) :=
  (@gt_ball_lp_restriction R m (0:T) 2 (r/2) r _ (ler1n R 2) hsr (hDuC i j)).1.
have hb := @mk2_7_6_half_ball_mean_gradient_bound R m k r d Fg b hr hDu hG
  (fun i j => conj (hLC i j) (hB i j)) hGrad.
have hOff2 i j x : ~ U (r/2) x -> V2 i j x=0 := hVO i j x.
have hM := hMorrey r V V2 hr hV2 hOff2 hV2lp hVlp.
have eP : (1-m%:R/p : R) = 1/2.
  have hmNZ : (m%:R:R) != 0 by rewrite pnatr_eq0 -lt0n.
  have hm2 : (m%:R:R)/(2 * m%:R) = 1/2.
    by rewrite [2 * m%:R]mulrC invfM mulrA mulfV ?mul1r.
  have hHalf : (1/2:R)+1/2 = 1 by rewrite -splitr.
  rewrite hm2.
  transitivity ((1/2:R)+1/2-1/2); first by rewrite hHalf.
  by rewrite addrK.
have hOsc x y : K (r/2) x -> K (r/2) y ->
    NH (V x-V y) <= A0 * P r (-1/2-m%:R/2) * E * P (NX (x-y)) (1/2).
  move=> hx hy.
  have hX : NX (x-(0:T)) <= r/2 by rewrite subr0; exact hx.
  have hY : NX (y-(0:T)) <= r/2 by rewrite subr0; exact hy.
  have H := hM x y hX hY.
  rewrite eP in H.
  apply: le_trans H _.
  have hBCut := ler_wpM2l (mulr_ge0 (ltW hDelta) (real_power_nonnegative (NX (x-y)) (1/2)))
    (le_trans hVp (ler_wpM2l (ltW hC) hAff)).
  apply: le_trans hBCut _.
  have e : Delta * P (NX (x-y)) (1/2) * (C * (Caff * P r (-1/2-m%:R/2) * E)) =
      A0 * P r (-1/2-m%:R/2) * E * P (NX (x-y)) (1/2) by rewrite /A0; ring.
  by rewrite e.
have ho : 0 < omega := (euclidean_unit_ball_volumeE R m).2.
pose mass := omega * r^+m.
have hMass : 0 < mass by rewrite /mass mulr_gt0 ?exprn_gt0.
have hTot : mu r setT=mass%:E.
  rewrite /measure_restrict setIT.
  have eU : U r=[set x : T | `|x-(0:T)| < r] by apply/seteqP; split=> x /=; rewrite inner_norm_topologyE.
  by rewrite eU euclidean_ball_measure.
have hCap' := @mk2_7_6_finite_mass_essential_l2 R T (mu r) (hm r) mass hMass hTot
  (Grad Fg) (Num.sqrt m%:R * lambda) hG (fun x => inner_norm_nonnegative hH _)
  (mulr_ge0 (sqrtr_ge0 _) hLambda) hCap.
split.
- rewrite /bound.
  have h := ler_wpM2l (mulr_ge0 (ltW hGamma0)
    (real_power_nonnegative r (-(m%:R/2)))) hCap'.
  apply: le_trans h _.
  have eMass := @mk2_7_6_ball_sqrt_scaling R r omega m hr ho.
  have eP' : (-(m%:R/2):R) = -m%:R/2 by rewrite mulNr.
  have hInv := @mk2_7_6_inverse_ball_weight R r (Gamma0 * Num.sqrt m%:R * Num.sqrt omega * lambda) m hr.
  have e : Gamma0 * P r (-(m%:R/2)) * (Num.sqrt m%:R * lambda * Num.sqrt mass) =
      P r (-m%:R/2) * (P r (m%:R/2) * (Gamma0 * Num.sqrt m%:R * Num.sqrt omega * lambda)).
    by rewrite eMass eP'; ring.
  have eC0 : C0 * lambda = lambda+(Gamma0 * Num.sqrt m%:R * Num.sqrt omega * lambda).
    by rewrite /C0 mulrDl mul1r.
  rewrite e hInv eC0.
  by rewrite lerDr.
move=> N0 hN0 hDom.
have hFinal := @mk2_7_6_quarter_ball_estimate R m k r A0 B0 E d V b hm0 hr hA0 hE
  hb hOff hOn hOsc N0 hN0 hDom.
apply: le_trans hFinal _.
rewrite lee_fin /bound.
have hGap : B0+2 * A0 <= Gamma0 by rewrite /Gamma0 lerDr ler01.
exact (ler_wpM2r hE (ler_wpM2r (real_power_nonnegative _ _) hGap)).
Qed.
End FirstApproximationEstimate.
