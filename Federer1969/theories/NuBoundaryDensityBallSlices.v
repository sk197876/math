(** Federer (1969), 4.2.15, pp. 411--412, modulo nu on p. 431:
    the boundary of the canonical ball part of a modular cycle
    has the same class as the p. 429 distance slice. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  IsotropyGroupTopology
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  CurrentDomain CurrentSpaces
  CurrentBoundary CurrentIntegrationCriterion NormalCurrentsUP SmoothCompactSet
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentAlgebra
  IntegralCurrentNegate
  SmoothCompactNeighbourhoods BoundaryRectifiabilityLocalReplacement
  CurrentSlicesUP CurrentSliceMonotoneIntegral LipschitzConstant
  EuclideanLebesgueBoxes LebesgueScalarMeasure MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasureSubsetIntegral MeasureFiniteUpperApproximant PartialFunctionUP
  PartialFunctionBasic PartialZeroExtension ExtendedRealOrderTopology
  FlatChainsModNuCongruence FlatChainsModNuRepresentative FlatChainsModNuSplit
  FlatChainsModNuMass FlatChainsModNuBoundaryApprox FlatChainsModNuClosedSplits
  FlatChainsModNuInterior FlatChainsModNuSliceLimit
  FlatChainsModNuSliceMassIntegral
  BoundaryRectifiabilityBallSlice NuDeformationMassZero.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryDensityBallSlices.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation gif p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation intIn J p :=
  (@is_integral_current_supported_in R h2 n Full hFull p J).
Local Notation rep p :=
  (@is_integration_representable_current R h2 n p Full hFull).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation VV p := (@nu_variation R h2 n Full hFull nu p).
Local Notation splitW p := (@nu_split_witness R h2 n Full hFull nu p).
Local Notation part p := (@nu_split_part R h2 n Full hFull nu p).
Local Notation L1 := (@lebesgue_scalar_measure R).
Variable j : nat.
Variable T : C j.+1.
Hypothesis hT : gif j.+1 T.
Hypothesis hM : (Mnu j.+1 T < +oo)%E.
Hypothesis hB : cong j (bd j T) 0.
Variable a : X.
Local Notation u := (ball_distance a).
Local Notation Ball r := (@current_slice_closed_sublevel R n Full u r).
Local Notation Sl r := (@nu_slice_representative R h2 n Full hFull nu j u r T).
Local Notation S r := (part j.+1 (Ball r) T).

(** Source for [nu_boundary_density_ball_split]: the canonical
    ball part in Federer 4.2.15, p. 412, is the splitting part
    of the relatively closed ball by 4.2.26, pp. 428--429. *)
Lemma nu_boundary_density_ball_split r : splitW j.+1 (Ball r) T (S r).
Proof.
have hC : closed (Ball r).
  apply: preimage_closed (@closed_le R r) => x _.
  exact: (@continuous_comp UT _ _ set_val u x
    (@set_type_val_continuous _ _ x) (@ball_distance_continuous R n a _)).
exact: (federer_4_2_26_split_part hT hM
  (federer_4_2_26_closed_splits hC hT hM)).1.
Qed.

(** Source for [nu_boundary_density_ball_boundary_slice]: the boundary
    identity of Federer 4.2.15, p. 412, becomes equality of classes
    using the splitting congruence and slice on pp. 428--429. *)
Lemma nu_boundary_density_ball_boundary_slice r :
  cong j (bd j (S r)) (Sl r).
Proof.
have hBd := nu_global_boundary_integral_flat hT.
have h0 : gif j 0 by exists (@closed_ball_index R n (0 : X) 1);
  exact: integral_flat_current_zero_supported.
have hM0 : (Mnu j 0 < +oo)%E by rewrite nu_deformation_zero_mass ltry.
have hM' : (Mnu j (bd j T) < +oo)%E.
  by rewrite (federer_4_2_26_mass_congruence hB).
have hW0 : splitW j (Ball r) 0 0.
  have [hm [_ ht]] := nu_variation_total h0 hM0.
  have hv B : VV j 0 B = 0%E.
    apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
    apply: le_trans (measure_mono hm (subsetT _)) _.
    by rewrite ht nu_deformation_zero_mass.
  split=> //; split=> //; rewrite subrr; split; last by rewrite !hv.
  by move=> B; rewrite !hv adde0.
have hW := federer_4_2_26_split_congruence h0 hBd hM0
  (nu_congruent_sym hB) hW0.
have hP := (federer_4_2_26_split_part hBd hM' (ex_intro _ 0 hW)).2 _ hW.
have hId := @nu_deformation_congruent_refl R h2 n Full hFull nu j
  (bd j (S r)).
have hEq := nu_congruent_sub hId hP.
by rewrite subr0 in hEq.
Qed.

(** Source for [nu_boundary_density_ball_coarea]: integrate the
    boundary masses in 4.2.15, p. 412, using the distance slice inequality
    of Federer 4.2.26, p. 429. *)
Lemma nu_boundary_density_ball_coarea (s t : \bar R) : (s < t)%E ->
  (measure_subset_upper_integral L1
    (current_slice_monotone_extended_interval s t)
    (partial_function_total (fun r => Mnu j (bd j (S r)))) <=
    VV j.+1 T (current_slice_monotone_extended_band
      (fun z : UT => u (set_val z)) s t))%E.
Proof.
move=> hst.
have [J [Ps [hPs [hTJ _]]]] :=
  @nu_variation_data R h2 n Full hFull nu j.+1 T hT.
have [D hJD] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) Full hFull J.
have [Rs [Qs [hR [hQ hser]]]] :=
  @federer_4_2_26_boundary_approximation R h2 n Full hFull nu J j T hT hTJ.
have normal_rep d A : intIn J d A -> rep d A.
  by move=> hA; exact: (integral_current_normal_supported hA).1.1.1.
have normal_sub d A B : intIn J d A -> intIn J d B -> rep d (A - B).
  move=> hA hB0; apply: normal_rep.
  exact: integral_current_add_supported hA
    (integral_current_negate_supported hB0).
have hRr i := normal_rep _ _ (hR.1 i).
have hDr i := normal_sub _ _ _ (hR.1 i.+1) (hR.1 i).
have hQr i := normal_rep _ _ (hQ.1 i).
have hEr i := normal_sub _ _ _ (hQ.1 i.+1) (hQ.1 i).
have hBI i := integral_current_boundary_supported (hR.1 i).
have hBr i := normal_rep _ _ (hBI i).
have hGr i := normal_sub _ _ _ (hQ.1 i) (hBI i).
have hMB : (Mnu j (bd j T) < +oo)%E.
  by rewrite (federer_4_2_26_mass_congruence hB) nu_deformation_zero_mass ltry.
have hI := @federer_4_2_26_slice_mass_integral R h2 n Full hFull nu u
  (ball_distance_lipschitz a) J D hJD j T hT hTJ Rs Qs
  hRr hDr hQr hEr hBr hGr s t hM hMB hR hQ hser hst.
have e : (fun r => Mnu j (bd j (S r))) = (fun r => Mnu j (Sl r)).
  apply: funext=> r.
  exact: (federer_4_2_26_mass_congruence
    (nu_boundary_density_ball_boundary_slice r)).
rewrite e; apply: le_trans hI _.
have hMu := (nu_variation_total hT hM).1.
exact: extended_scale_le_one
  (metric_lipschitz_constant_nonnegative (ball_distance_lipschitz a))
  (@ball_distance_lipschitz_constant R n a) (measure_nonnegative hMu _).
Qed.

(** Source for [nu_boundary_density_ball_boundary_finite_almost]:
    the modular integration estimate on p. 429 supplies the finite
    boundary mass needed in the degree induction of 4.2.16, pp. 413--414. *)
Theorem nu_boundary_density_ball_boundary_finite_almost :
  measure_almost_everywhere L1 [set r | (Mnu j (bd j (S r)) < +oo)%E].
Proof.
have hst := lt_trans (ltNyr (0 : R)) (ltry (0 : R)).
have hI := nu_boundary_density_ball_coarea hst.
set A := current_slice_monotone_extended_interval (-oo)%E (+oo)%E in hI.
set F := partial_function_total (fun r : R => Mnu j (bd j (S r))) in hI.
have hAt : A = setT.
  apply/seteqP; split=> // r _.
  by change ((-oo < r%:E < +oo)%E); rewrite ltNyr ltry.
have [hm [_ ht]] := nu_variation_total hT hM.
have hFin : (measure_subset_upper_integral L1 A F < +oo)%E.
  apply: le_lt_trans hI _.
  apply: le_lt_trans (measure_mono hm (subsetT _)) _.
  by rewrite ht.
have hA := finite_upper_integral_below_infinity_almost
  (lebesgue_scalar_is_measure R) hFin.
apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _ hA).
move=> r [v [hv hvF]]; move/partial_function_zero_extension_graph: hv.
move=> [[_ hv]|[hOut _]].
  change (Mnu j (bd j (S r)) = v) in hv.
  by change (Mnu j (bd j (S r)) < +oo)%E; rewrite hv.
exfalso; apply: hOut; by change (A r); rewrite hAt.
Qed.
End NuBoundaryDensityBallSlices.
