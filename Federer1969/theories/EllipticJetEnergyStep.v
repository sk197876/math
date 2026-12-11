(** Federer (1969), 5.2.5, p. 539. Apply the homogeneous
    estimate to each coordinate word, then take the
    square root of the factorial-weighted squared sum. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  InnerMetric InnerNorm HilbertFormCompactness CoveringFamilyUP MetricClosedBalls
  NormMetric RealNormUP NormRegularity NormClassOneUP NormHigherDifferentialUP EuclideanNormClosedBalls
  ContinuousMultilinearSealed CurrentMapDifferential SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP RestrictedIntegralIdentity
  BorelRegularMeasureUP TopologicalBorel SummableRealFunctionUP PartialFunctionBasic
  ExtendedPositivePower RealPowerNaturalHausdorff
  EllipticL2 EllipticL2SquaredIntegral EllipticSystemForms EllipticTestGradient
  EllipticLocalMeasurability EllipticCompactL2Norm EllipticHomogeneousBallNorm
  ConstantEllipticHarmonic EllipticJetFields EllipticJetBallNorm EllipticJetCompactNorm
  EllipticCoordinateWordHarmonic
  EllipticWordBallNorm EllipticCoordinateEnergySum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section JetEnergy.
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
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variables (U : set X) (A : S_m H R^o 2) (f : X -> Y).
Variables (c M : R) (b : T).
Local Notation N i := (@elliptic_jet_ball_l2_norm R m k U f i).
Local Notation J i := (@elliptic_jet R m k U f i).

(** Source for [elliptic_weighted_jet_ball_norm]: the
    factorial weight in the first displayed inequality
    of Federer 5.2.5, p. 538. *)
Definition elliptic_weighted_jet_ball_norm i r :=
  ((Num.sqrt (i`!%:R : R))%:E * N i b r)%E.

(** Source for [elliptic_jet_ball_energy_step]: the
    one-order estimate in Federer 5.2.5, p. 539,
    and the positivity of the multiplier for an
    infinite outer L² norm. *)
Theorem elliptic_jet_ball_energy_step i (r rho : R) :
  (c <= M)%R ->
  (symmetric_operator_norm GH.1 (fun a : R^o => (`|a|)%R) A <= M%:E)%E ->
  is_strong_ellipticity_bound A c -> is_constant_elliptic_harmonic U A f ->
  (forall s : {ffun 'I_i -> 'I_m},
    is_constant_elliptic_harmonic U A (@elliptic_coordinate_word R m k U f i s)) ->
  (0 < r)%R -> (r < rho)%R -> metric_open_ball b rho `<=` [set x : T | U x] ->
  (elliptic_weighted_jet_ball_norm i.+1 r <=
    (Num.sqrt (M/c) / (rho-r))%:E * elliptic_weighted_jet_ball_norm i rho)%E.
Proof.
move=> hcM hM hStrong hf hWords hr hGap hBR.
have hc := hStrong.1.
have hMPos := lt_le_trans hc hcM.
have hd : (0 < rho-r)%R by rewrite subr_gt0.
have hC : (0 < M/c)%R := divr_gt0 hMPos hc.
have hFactor : (0 < Num.sqrt (M/c) / (rho-r))%R.
  by apply: divr_gt0=> //; rewrite sqrtr_gt0.
pose Br := metric_open_ball b r.
pose BR := metric_open_ball b rho.
pose nu := measure_restrict mu Br.
pose hn := measure_restrict_is_measure hm Br.
have hBr : Br `<=` [set x : T | U x] by move=> x hx; exact: hBR x (lt_trans hx hGap).
have hBall s : measure_measurable mu (metric_open_ball b s).
  exact: (borel_regular_borel_measurable hm (euclidean_lebesgue_borel_regular R m)
    (open_borel_set (metric_open_ball_open b s))).
have [hOut0 _] := @elliptic_jet_ball_subset_square_integral R m k U f hf.1 i b rho hBR.
case hOutE : (N i b rho) => [low| |].
2: {
  have hWeight : (0 < (Num.sqrt (i`!%:R : R))%:E)%E.
    by rewrite lte_fin sqrtr_gt0 ltr0n fact_gt0.
  by rewrite /elliptic_weighted_jet_ball_norm ?hOutE
    (gt0_muley hWeight) (gt0_muley (lte_tofin hFactor)) leey.
}
2: by move: hOut0; rewrite hOutE leeNy_eq.
have [hl hLo] := @elliptic_jet_ball_finite_square_integral R m k U f hf.1 i b rho low hBR hOutE.
have hIR := (@restricted_integral_zero_extension_iff R T mu hm BR _ _ (hBall rho)).2 hLo.
pose K := @metric_closed_ball R NT b r.
have hK : @compact NT K := @euclidean_norm_closed_ball_compact R m b r.
have hOpenBall (s : R) : metric_open_ball b s = [set x : T | (NX (x-b) < s)%R].
  apply: funext=> x; apply: propext.
  change ((mdist b x < s)%R <-> (NX (x-b) < s)%R).
  by rewrite inner_metric_distanceE -opprB inner_normN.
have hKU : K `<=` U.
  move=> x hx; apply: (@hBR x); rewrite hOpenBall.
  rewrite /K euclidean_norm_closed_ballE in hx.
  exact: le_lt_trans hx hGap.
have hBK : Br `<=` K.
  move=> x hx; rewrite /K euclidean_norm_closed_ballE.
  rewrite /Br hOpenBall in hx; exact: ltW hx.
have hClosed : metric_closed_ball b r `<=` [set x : T | U x].
  by move=> x hx; exact: hBR x (le_lt_trans hx hGap).
have [high hInE] := @elliptic_jet_ball_finite_inside R m k U f b r i.+1 hf.1 hClosed.
have [hh hHi] := @elliptic_jet_ball_finite_square_integral R m k U f hf.1 i.+1 b r high hBr hInE.
have hIr := (@restricted_integral_zero_extension_iff R T mu hm Br _ _ (hBall r)).2 hHi.
pose W := [the finType of {ffun 'I_i -> 'I_m}].
pose g (s : W) := @elliptic_coordinate_word R m k U f i s.
pose dg s := @current_map_differential R m k U (g s).
have hSmall (s : W) : exists a : R, (0 <= a)%R /\
    elliptic_ball_l2_norm b r (partial_function_total
      (fun x : T => (dg s x : inner_metric_space hH))) = a%:E /\
    is_measure_integral nu (real_total_integrand (fun x => (NH (dg s x))^+2)%R) (a^+2)%:E.
  have hClassD := elliptic_gradient_hilbert_continuous ((hWords s).1 1%N).
  have [a ha] := @elliptic_continuous_field_compact_l2_finite R m H
    (@euclidean_hom_inner_product R m k) hH U K Br (dg s) hK hKU hBK hClassD.
  have hMeas := @elliptic_restricted_continuous_field_measurable R m H
    (@euclidean_hom_inner_product R m k) hH U Br (dg s) hBr hClassD.
  have h0 := elliptic_l2_norm_nonnegative hn hMeas.
  have hI := @elliptic_total_l2_squared_integral R T nu H _ hH
    (fun x : T => (dg s x : inner_metric_space hH)) hn hMeas.
  have hEq : elliptic_l2_norm nu
      (partial_function_total (fun x : T => (dg s x : inner_metric_space hH))) = a%:E := ha.
  rewrite hEq lee_fin in h0.
  exists a; split=> //; split=> //.
  by move: hI; rewrite hEq /extended_positive_power (real_power_natural_exponent 2%N h0).
have hLarge (s : W) := @elliptic_coordinate_word_ball_finite R m k U f i b rho low s
  hBR hf.1 ((hWords s).1 0%N) hOutE.
pose a s := sval (cid (hSmall s)).
pose p s := sval (cid (hLarge s)).
have ha s := svalP (cid (hSmall s)).
have hp s := svalP (cid (hLarge s)).
have hOne (s : W) : (Num.sqrt c * a s <= Num.sqrt M * p s / (rho-r))%R.
  exact: (@elliptic_homogeneous_ball_l2_estimate R m k U A c M (g s) b r rho (a s) (p s)
    (ltW hMPos) hM hStrong (hWords s) hr hGap hBR (ha s).2.1 (hp s).2.1).
have hSq := @elliptic_coordinate_energy_summed_transition R m k Z ev ZN hZ U f i
  (J i) (J i.+1) b r rho c M a p high low hc (ltW hMPos) hGap hBr hBR
  (fun x hx => @elliptic_jet_actual R m k U f i x hf.1 hx)
  (fun x hx => @elliptic_jet_actual R m k U f i.+1 x hf.1 hx)
  (fun s => (ha s).1) (fun s => (hp s).1)
  (fun s => (ha s).2.2) (fun s => (hp s).2.2) hIr hIR hOne.
rewrite /elliptic_weighted_jet_ball_norm hInE ?hOutE -!EFinM lee_fin.
have hSqrt := ler_wsqrtr hSq.
rewrite (@sqrtrM R _ _ (ler0n R i.+1`!)) sqrtr_sqr (ger0_norm hh) in hSqrt.
have hInv0 : (0 <= (rho-r)^-1)%R by rewrite invr_ge0; exact: ltW hd.
have hRight0 := mulr_ge0 (ltW hC) (sqr_ge0 ((rho-r)^-1)).
rewrite (@sqrtrM R _ _ hRight0) (@sqrtrM R _ _ (ltW hC))
  (@sqrtrM R _ _ (ler0n R i`!)) !sqrtr_sqr (ger0_norm hl) (ger0_norm hInv0) in hSqrt.
exact: hSqrt.
Qed.
End JetEnergy.
