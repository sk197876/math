(** Federer (1969), 4.2.15, p. 412, modulo nu on p. 431:
    the canonical ball part has an integral flat representative
    supported in each slightly larger ball. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  IsotropyGroupTopology
  GrassmannAbbreviations EuclideanInnerProduct CurrentDomain CurrentSpaces
  CurrentBoundary CurrentIntegrationCriterion CurrentSupportGeometry
  CurrentSlicesUP
  SmoothCompactSet IntegralCurrentClassesUP MeasureUP MeasureBasic
  MeasureAlmostBasic
  MeasureAlmostUP CompactSupportFunctionUP CompactSupportDaniellSupport
  CompactSupportFunctionLattice MeasureConullZeroIntegral
  MeasureIntegralUniqueness
  RealIntegralFunctionalUP SummableRealFunctionUP PartialFunctionUP
  FlatChainsModNuCongruence FlatChainsModNuRepresentative FlatChainsModNuSplit
  FlatChainsModNuMass FlatChainsModNuSupportEqual
  FlatChainsModNuVariationMeasure
  FlatChainsModNuWeakVariation BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityLocalReplacement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryDensityClosedSupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm ip)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation gif p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation sptNu p := (@nu_support R h2 n Full hFull nu p).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation VV p := (@nu_variation R h2 n Full hFull nu p).
Local Notation B a r := (@closed_ball_index R n a r).
Local Notation sub a r := (@current_slice_closed_sublevel R n Full
  (ball_distance a) r).
Local Notation splitW p := (@nu_split_witness R h2 n Full hFull nu p).

(** Source for [nu_boundary_density_modular_support_carrier]: the
    support identity of Federer 4.2.26, p. 427, places the modular
    support inside every closed carrier of its variation. *)
Lemma nu_boundary_density_modular_support_carrier p (T : C p) (K : set XT) :
  gif p T -> (Mnu p T < +oo)%E -> closed K ->
  VV p T [set z : UT | ~ K (set_val z)] = 0%E -> sptNu p T `<=` K.
Proof.
move=> hT hMT hK hNull x hx.
apply: contrapT=> hOut.
have [J [Rs [hRs [hTJ hApprox]]]] :=
  @nu_variation_data R h2 n Full hFull nu p T hT.
have eS := federer_4_2_26_weak_variation_support_eq hRs hT hTJ hApprox hMT.
pose xU : UT := exist _ x (mem_set (Logic.I : Full x)).
have hSU : compact_support_daniell_support (nu_weak_variation_limit hRs) xU.
  by rewrite eS.
pose W := [set z : UT | ~ K (set_val z)].
have hW : open W.
  exact: ((@continuousP UT XT set_val).1
    (@set_type_val_continuous XT Full) _ (closed_openC hK)).
apply: hSU; exists W; last exact hOut.
split; first exact hW.
move=> f hf hSupp.
have [hm [_ [hFunc _]]] :=
  federer_4_2_26_variation_measure_total hRs hT hTJ hApprox hMT.
have eh := nu_variationE hRs hT hMT hTJ hApprox.
have hAE : measure_almost_everywhere (nu_weak_variation_measure hRs)
    [set z | partial_function_graph (real_total_integrand f) z 0%E].
  rewrite -eh; apply: (measure_null_subset (B:=W)
    (nu_variation_total hT hMT).1 _ hNull) => z hGraph.
  apply: contrapT=> hz; apply: hGraph.
  have ez := real_function_zero_off_support (fun hs => hz (hSupp z hs)).
  change (partial_function_graph (real_total_integrand f) z 0%E).
  by rewrite real_total_integrand_graph ez.
have hZero := measure_almost_zero_integral hm hAE.
have hVal := hFunc f hf.
apply: EFin_inj.
exact: measure_integral_unique hVal hZero.
Qed.

(** Source for [nu_boundary_density_ball_representative]: the local
    ball part in Federer 4.2.15, p. 412, can be represented inside
    a slightly larger ball by the neighborhood assertion on p. 425. *)
Lemma nu_boundary_density_ball_representative p (T Q : C p) a r :
  0 < r -> splitW p (sub a r) T Q ->
  exists P : C p, gif p P /\ cong p Q P /\
    spt p P `<=` smooth_compact_carrier (B a (2 * r)).
Proof.
move=> hr [hQ [hM [_ [hQOut _]]]].
have hC : @closed XT (smooth_compact_carrier (B a r)) :=
  compact_closed (@metric_hausdorff R XT) (smooth_compact_is_compact _).
have hN : sptNu p Q `<=` smooth_compact_carrier (B a r).
  exact: (nu_boundary_density_modular_support_carrier hQ hM hC hQOut).
apply: federer_4_2_26_neighbourhood_representative hQ _ => x hx.
have hxr : NX (x - a) <= r := hN x hx.
exists r; split; first exact hr.
move=> y hy; change (NX (x + y - a) <= 2 * r).
have ex : x + y - a = (x - a) + y by rewrite addrAC.
rewrite ex.
apply: le_trans (real_seminorm_triangle (inner_norm_real_norm ip).1 _ _) _.
have := lerD hxr (ltW hy).
lra.
Qed.
End NuBoundaryDensityClosedSupport.
