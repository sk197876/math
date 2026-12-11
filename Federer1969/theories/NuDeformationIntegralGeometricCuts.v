(** Federer (1969), 4.2.26, p. 431, (4.2.14)^nu. The modular
    sublevel split and slice mass bound of pp. 427--429 yield sublevel
    representatives of finite modular normal mass, as needed for the
    cycle proof of 4.2.14, p. 411. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic LipschitzConstant
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentSupportGeometry CurrentIntegrationCriterion CurrentMassSealed
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentAlgebra
  IntegralCurrentNegate NormalCurrentsUP LebesgueScalarMeasure
  CurrentSliceMonotoneIntegral FlatChainsModNuSplit FlatChainsModNuSize
  FlatChainsModNuCongruence FlatChainsModNuNormalMass FlatChainsModNuMass
  FlatChainsModNuBoundaryApprox
  FlatChainsModNuSublevelDelta FlatChainsModNuSublevelSplits
  FlatChainsModNuSliceLimit FlatChainsModNuSliceMassIntegral
  NuDeformationMassZero
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  PartialExtendedOrderLoci MeasureSubsetIntegral MeasureFiniteUpperApproximant.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricNormalCuts.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation gif d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation gifIn J d :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull d J).
Local Notation intIn J d :=
  (@is_integral_current_supported_in R h2 n Full hFull d J).
Local Notation rep d :=
  (@is_integration_representable_current R h2 n d Full hFull).
Local Notation Mnu d := (@nu_mass R h2 n Full hFull nu d).
Local Notation VV d := (@nu_variation R h2 n Full hFull nu d).
Local Notation bd d := (@current_boundary R h2 n d Full hFull).
Local Notation spt d := (@current_support R h2 n Full hFull d).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation sub u r := ([set x : UT | u (set_val x) <= r]).
Local Notation part d A := (@nu_split_part R h2 n Full hFull nu d A).
Local Notation splitW d A := (@nu_split_witness R h2 n Full hFull nu d A).
Local Notation Sl j u r T :=
  (@nu_slice_representative R h2 n Full hFull nu j u r T).

(** Source for [nu_deformation_integral_geometric_zero_split]: the
    restriction of the zero boundary class in the cycle proof of
    Federer 4.2.14, p. 411, is zero modulo nu by the splitting identity
    of 4.2.26, p. 428. *)
Lemma nu_deformation_integral_geometric_zero_split d (A : set UT) :
  gif d 0 -> splitW d A 0 0.
Proof.
move=> h0.
have hM : (Mnu d 0 < +oo)%E by rewrite nu_deformation_zero_mass ltry.
have [hm [_ ht]] := nu_variation_total h0 hM.
have hv B : VV d 0 B = 0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative hm _) andbT.
  apply: le_trans (measure_mono hm (subsetT _)) _.
  by rewrite ht nu_deformation_zero_mass.
split=> //; split=> //; rewrite subrr; split; last by rewrite !hv.
by move=> B; rewrite !hv adde0.
Qed.

(** Source for [nu_deformation_integral_geometric_cycle_slice_mass]:
    because the actual boundary is zero, the mass of the modular slice
    (Federer 4.2.26, p. 429) is the modular boundary mass of any
    sublevel splitting witness. *)
Lemma nu_deformation_integral_geometric_cycle_slice_mass j
    (T S : C j.+1) (u : X -> R) r :
  gif j.+1 T -> (Mnu j.+1 T < +oo)%E -> bd j T = 0 ->
  splitW j.+1 (sub u r) T S ->
  Mnu j (bd j S) = Mnu j (Sl j u r T).
Proof.
move=> hT hMT hBT hS.
have hB := nu_global_boundary_integral_flat hT.
rewrite hBT in hB.
have hMB : (Mnu j 0 < +oo)%E by rewrite nu_deformation_zero_mass ltry.
have hZero := @nu_deformation_integral_geometric_zero_split j (sub u r) hB.
have hC0 := (federer_4_2_26_split_part hB hMB (ex_intro _ 0 hZero)).2 _ hZero.
have hCS := (federer_4_2_26_split_part hT hMT (ex_intro _ S hS)).2 _ hS.
rewrite /nu_slice_representative hBT -[bd j S]subr0.
exact: (federer_4_2_26_mass_congruence
  (nu_congruent_sub (nu_congruent_boundary hCS) hC0)).
Qed.

(** Source for [nu_deformation_integral_geometric_normal_cuts]:
    Federer 4.2.14, p. 411, the normality of sublevel restrictions
    almost everywhere, using modular split and slice results from
    4.2.26, pp. 428--429. All representatives lie in one compact index. *)
Lemma nu_deformation_integral_geometric_normal_cuts j (T : C j.+1)
    (u : X -> R) (J D : Index) a b :
  @is_metric_lipschitz R XT (real_line_metric R) setT u ->
  (forall x, smooth_compact_carrier J x ->
    norm_domain_interior NX (smooth_compact_carrier D) x) ->
  gif j.+1 T -> (Mnu j.+1 T < +oo)%E -> bd j T = 0 ->
  (forall x, spt j.+1 T x ->
    norm_domain_interior NX (smooth_compact_carrier J) x) ->
  (forall x, smooth_compact_carrier J x -> a < u x < b) -> a < b ->
  measure_almost_everywhere_on L1 `]a,b[ [set r | exists S : C j.+1,
    gifIn D j.+1 S /\ splitW j.+1 (sub u r) T S /\
    (Mnu j (bd j S) < +oo)%E].
Proof.
move=> hu hJD hT hMT hBT hTJ hab hlt.
have [Rs [Qs [hRa [hQa hser]]]] :=
  @federer_4_2_26_boundary_approximation R h2 n Full hFull nu J j T hT hTJ.
have normal_rep d A : intIn J d A -> rep d A.
  by move=> hA; exact: (integral_current_normal_supported hA).1.1.1.
have normal_sub d A B : intIn J d A -> intIn J d B -> rep d (A - B).
  move=> hA hB; apply: normal_rep.
  exact: integral_current_add_supported hA
    (integral_current_negate_supported hB).
have hRI := hRa.1.
have hQI := hQa.1.
have hRr i := normal_rep _ _ (hRI i).
have hDr i := normal_sub _ _ _ (hRI i.+1) (hRI i).
have hQr i := normal_rep _ _ (hQI i).
have hEr i := normal_sub _ _ _ (hQI i.+1) (hQI i).
have hBI i := integral_current_boundary_supported (hRI i).
have hBr i := normal_rep _ _ (hBI i).
have hGr i := normal_sub _ _ _ (hQI i) (hBI i).
have hMB : (Mnu j (bd j T) < +oo)%E.
  by rewrite hBT nu_deformation_zero_mass ltry.
have [hae hS] := federer_4_2_26_sublevel_delta hu hJD hRI hRr hDr
  hT hTJ hMT hRa.2.1 hRa.2.2.1 hRa.2.2.2.1 hab hlt.
have hI := @federer_4_2_26_slice_mass_integral R h2 n Full hFull nu u hu
  J D hJD j T hT hTJ Rs Qs hRr hDr hQr hEr hBr hGr
  (-oo)%E (+oo)%E hMT hMB hRa hQa hser
  (lt_trans (ltNyr (0 : R)) (ltry (0 : R))).
set f := partial_function_total (fun r => Mnu j (Sl j u r T)) in hI.
set A := current_slice_monotone_extended_interval (-oo)%E (+oo)%E in hI.
have hAt : A = setT.
  apply/seteqP; split=> // r _.
  by change ((-oo < r%:E < +oo)%E); rewrite ltNyr ltry.
have hIf : (measure_subset_upper_integral L1 A f < +oo)%E.
  apply: le_lt_trans hI _.
  have [hm [_ ht]] := nu_variation_total hT hMT.
  have hBandFin : (VV j.+1 T (current_slice_monotone_extended_band
      (fun z : UT => u (set_val z)) (-oo)%E (+oo)%E) < +oo)%E.
    by apply: le_lt_trans (measure_mono hm (subsetT _)) _; rewrite ht.
  apply: lte_mul_pinfty => //.
  by rewrite lee_fin metric_lipschitz_constant_nonnegative.
have hfin := finite_upper_integral_below_infinity_almost
  (lebesgue_scalar_is_measure R) hIf.
have hf : measure_almost_everywhere L1 [set r | (Mnu j (Sl j u r T) < +oo)%E].
  apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _ hfin).
  move=> r [v [hv hvF]].
  move/partial_function_zero_extension_graph: hv => [[_ hv]|[hNot _]].
  - change (Mnu j (Sl j u r T) = v) in hv.
    by change (Mnu j (Sl j u r T) < +oo)%E; rewrite hv.
  exfalso; apply: hNot.
  by change (A r); rewrite hAt.
apply/measure_almost_everywhere_on_implication.
have hae' := (measure_almost_everywhere_on_implication L1 _ _).1 hae.
apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _
  (measure_almost_everywhere_and (lebesgue_scalar_is_measure R) hae' hf)).
move=> r [hr hF] hInt.
have [S [hSD [_ [hSW _]]]] := hS r (hr hInt).
exists S; split=> //; split=> //.
by rewrite (nu_deformation_integral_geometric_cycle_slice_mass hT hMT hBT hSW).
Qed.
End NuGeometricNormalCuts.
