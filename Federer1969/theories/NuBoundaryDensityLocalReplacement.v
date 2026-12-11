(** Federer (1969), 4.2.15, pp. 411--412, modulo nu on p. 431:
    a ball of small mass has a modular replacement with at most
    one quarter of its mass and controlled error in a fixed ball. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology lra ring num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct IsotropyGroupTopology
  CurrentDomain CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentSupportGeometry CurrentSlicesUP SmoothCompactSet
  IntegralCurrentClassesUP MeasureUP MeasureBasic MeasureAlmostUP
  LebesgueScalarMeasure RealPower RealPowerNaturalHausdorff
  FlatChainsModNuCongruence FlatChainsModNuRepresentative FlatChainsModNuMass
  FlatChainsModNuNormalMass
  FlatChainsModNuSize FlatChainsModNuSplit FlatChainsModNuSplitAlgebra
  FlatChainsModNuSplitDifference
  FlatChainsModNuSliceLimit FlatChainsModNuVariationNegate
  NuDeformationStatement NuDeformationClasses NuDeformationMassZero
  DeformationTheoremStatement
  BoundaryRectifiabilityBallSlice BoundaryRectifiabilityLocalReplacement
  NuBoundaryDensityBallSlices NuBoundaryDensityBallMass NuBoundaryDensityRadius
  NuBoundaryDensityClosedSupport NuBoundaryDensitySmallFilling
  NuBoundaryDensityRadialFilling NuBoundaryDensityCycleFilling
  NuBoundaryDensitySplits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryDensityLocalReplacement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation gif p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation Cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation VV p := (@nu_variation R h2 n Full hFull nu p).
Local Notation Fnu J p := (@nu_flat_size R h2 n Full hFull J nu p).
Local Notation splitW p := (@nu_split_witness R h2 n Full hFull nu p).
Local Notation part p := (@nu_split_part R h2 n Full hFull nu p).
Local Notation rectMod p := (@nu_deformation_in_class R h2 n nu p
  (@nu_rect_classes R h2 n Full hFull nu p)).
Local Notation gamma p := (@deformation_theorem_constant R n p).
Local Notation B a r := (@closed_ball_index R n a r).
Local Notation int J := (norm_domain_interior NX (smooth_compact_carrier J)).
Local Notation L1 := (@lebesgue_scalar_measure R).
Variable j : nat.
Variable T : C j.+1.
Hypotheses (hT : gif j.+1 T) (hMT : (Mnu j.+1 T < +oo)%E).
Hypothesis hCycle : Cong j (bd j T) 0.
Hypothesis hNu : (0 < nu)%N.
Variable a : X.
Local Notation u := (ball_distance a).
Local Notation Ball r := (@current_slice_closed_sublevel R n Full u r).
Local Notation P r := (part j.+1 (Ball r) T).
Local Notation f := (@nu_boundary_density_ball_mass R h2 n nu j T a).
Local Notation c := (replacement_constant (gamma j) j.+1).
Hypothesis hFpos : forall r : R, 0 < r -> 0 < f r.
Hypothesis hRect : measure_almost_everywhere L1
  [set r | 0 < r -> rectMod j (bd j (P r))].

(** Source for [nu_boundary_density_local_replacement]: combine the
    small-radius selection and the 4.2.10 filling of the ball boundary
    in the proof of Federer 4.2.15, pp. 411--412. Bound the fixed-index
    flat error by the deformation filling at the chosen small scale. *)
Lemma nu_boundary_density_local_replacement (d e l : R) (b : X) :
  0 < d -> 0 < e -> 0 < l ->
  f d < (c * d) ^+ j.+1 ->
  ((gamma j.+1)%:E * (2 * f d)%:E <= (e ^+ j.+1)%:E)%E ->
  smooth_compact_carrier (B a (2 * d)) `<=` int (B b l) ->
  exists r, 0 < r < d /\ exists Q S : C j.+1,
    splitW j.+1 (Ball r) T Q /\ gif j.+1 S /\
    spt j.+1 Q `<=` int (B b l) /\ spt j.+1 S `<=` int (B b l) /\
    (Mnu j.+1 S <= (f r / 4)%:E)%E /\
    (Fnu (B b l) j.+1 (S - Q) <= (2 * gamma j.+1 * e * f r)%:E)%E.
Proof.
move=> hd he hl hSmall hGate hIn.
have hG p : 0 <= gamma p by rewrite /deformation_theorem_constant
  mulr_ge0 ?exprn_ge0 ?ler0n.
have hc : 0 < c by rewrite /replacement_constant invr_gt0 !mulr_gt0
  ?ltr_wpDl ?ltr0n.
have hMu := (nu_variation_total hT hMT).1.
have hFV r := @nu_boundary_density_ball_mass_value R h2 n nu j T hT hMT a r.
have hf0 r : 0 <= f r by rewrite -lee_fin -hFV measure_nonnegative.
have hMono := @nu_boundary_density_ball_mass_monotone R h2 n nu j T hT hMT a.
have hBand := @nu_boundary_density_ball_band_slope R h2 n nu j T hT hMT
  a hCycle.
have [r [/andP [hr hrd] [hBr hBW]]] :=
  @nu_boundary_density_small_radius R j f (fun r => Mnu j (bd j (P r)))
    hf0 hMono hFpos hBand _ d c hRect hd hc hSmall.
pose g := real_power (f r) (j.+1%:R)^-1.
have hg : 0 <= g by exact: real_power_nonnegative.
have eG : g ^+ j.+1 = f r.
  rewrite /g -real_power_natural_exponent ?real_power_nonnegative //.
  rewrite (real_power_positive_iterate (hf0 r)) ?invr_gt0 ?ltr0n //.
  by rewrite mulVf ?pnatr_eq0 // real_power_one_exponent.
have hBallW := @nu_boundary_density_ball_split R h2 n nu j T hT hMT a r.
have [Q [hQ [eQ hQS]]] := @nu_boundary_density_ball_representative R h2 n
  nu j.+1 T (P r) a r hr hBallW.
have hSpl := nu_boundary_density_split_witness_transport hT hMT hQ hBallW eQ.
have hClos : closed (Ball r).
  apply: preimage_closed (@closed_le R r) => x _.
  exact: (@continuous_comp UT _ _ set_val u x
    (@set_type_val_continuous _ _ x) (@ball_distance_continuous R n a _)).
have eQM : Mnu j.+1 Q = (f r)%:E.
  rewrite -hFV; apply: (nu_boundary_density_split_piece_mass hSpl).
  have [_ [hMQ _]] := hSpl.
  exact: (nu_radon_closed_measurable (nu_variation_total hQ hMQ).2.1
    (closed_openC hClos)).
have eB := nu_congruent_boundary eQ.
have hR : rectMod j (bd j Q).
  have hP0 := @nu_deformation_in_class_flat R h2 n nu j
    (@nu_rect_classes R h2 n Full hFull nu j) (bd j (P r)) (hBr hr).
  have hBQ := nu_global_boundary_integral_flat hQ.
  exact: (@nu_deformation_in_class_congruent R h2 n nu j
    (@nu_rect_classes R h2 n Full hFull nu j)
    (bd j (P r)) (bd j Q) hP0 hBQ eB).1 (hBr hr).
have hM' : (Mnu j (bd j Q) <= ((4 * (gamma j + 1))^-1 * g ^+ j)%:E)%E.
  rewrite -(federer_4_2_26_mass_congruence eB).
  have eC : (4 * (gamma j + 1))^-1 * g ^+ j = c * (j.+1%:R * g ^+ j).
    by rewrite /c /replacement_constant [(_ * j.+1%:R)^-1]invfM -mulrA mulKf
      // pnatr_eq0.
  by rewrite eC; exact: hBW.
have h2r : 0 < 2 * r by rewrite mulr_gt0 ?ltr0n.
have [S [hS [hSB [hSM hSS]]]] := @nu_boundary_density_small_boundary_filling
  R h2 n nu j Q a (2 * r) g hNu h2r hg hQ hQS hR hM'.
rewrite eG in hSM.
pose D := S - Q.
have hD := nu_gif_sub hS hQ.
have hDQ : spt j.+1 D `<=` smooth_compact_carrier (B a (2 * r)).
  have -> : D = (-1) *: Q + S by rewrite scaleN1r addrC.
  exact: current_support_linear_subset hQS hSS.
have hD0 : Cong j (bd j D) 0.
  rewrite /D linearB /= -(subrr (bd j Q)).
  exact: nu_congruent_sub hSB
    (@nu_deformation_congruent_refl R h2 n Full hFull nu j (bd j Q)).
have hDM : (Mnu j.+1 D <= (2 * f r)%:E)%E.
  have hAdd := @federer_4_2_26_mass_subadditive R h2 n Full hFull nu j.+1
    S (-Q) hS (nu_gif_neg hQ).
  rewrite /D; apply: le_trans hAdd _.
  rewrite nu_mass_negate eQM.
  apply: le_trans (leeD hSM (lexx _)) _.
  rewrite -EFinD lee_fin; have := hf0 r; lra.
have hDMfin : (Mnu j.+1 D < +oo)%E := le_lt_trans hDM (ltry _).
have hCoef : (0 <= (gamma j.+1)%:E)%E by rewrite lee_fin hG.
have hGate' : ((gamma j.+1)%:E * Mnu j.+1 D <= (e ^+ j.+1)%:E)%E.
  apply: le_trans (lee_wpmul2l hCoef hDM) _.
  have hFrd : ((2 * f r)%:E <= (2 * f d)%:E)%E.
    have hLe : f r <= f d by apply: hMono; exact: ltW hrd.
    rewrite lee_fin; lra.
  exact: le_trans (lee_wpmul2l hCoef hFrd) hGate.
have [Z [hZ [hZD hZM]]] := @nu_boundary_density_cycle_filling_at_scale R h2 n
  nu j D e hNu hD hDMfin hD0 he hGate'.
have [W [hW [hWD [hWM hWS]]]] := @nu_boundary_density_radial_filling R h2 n
  nu a (2 * r) h2r j.+1 Z D hZ hD hZD hDQ.
have h2rd : 2 * r <= 2 * d by lra.
have hInside : smooth_compact_carrier (B a (2 * r)) `<=` int (B b l).
  move=> x hx; apply: hIn.
  exact: (le_trans hx h2rd).
have hF := @nu_boundary_density_flat_size_of_filling R h2 n nu b l hl
  j.+1 W D hW hD hWD (subset_trans hWS hInside) (subset_trans hDQ hInside).
exists r; split; first by rewrite hr hrd.
exists Q, S; split=> //; split=> //.
split; first exact: subset_trans hQS hInside.
split; first exact: subset_trans hSS hInside.
split=> //; apply: le_trans hF _; apply: le_trans hWM _.
apply: le_trans hZM _.
have hScale : (0 <= (gamma j.+1 * e)%:E)%E.
  by rewrite lee_fin; exact: mulr_ge0 (hG _) (ltW he).
apply: le_trans (lee_wpmul2l hScale hDM) _.
rewrite -EFinM lee_fin.
have -> : gamma j.+1 * e * (2 * f r) = 2 * gamma j.+1 * e * f r by ring.
exact: lexx.
Qed.
End NuBoundaryDensityLocalReplacement.
