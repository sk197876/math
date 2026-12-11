(** Federer (1969), 4.2.26, pp. 426–427 and 431. The actual
    approximating currents provide the weak and total-mass
    limits for their Euclidean variation measures. The modular
    limit variation is carried by the common compact. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct RealMetricBackground
  EuclideanDistributionMeasureContext IsotropyGroupTopology
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentSupportGeometry
  CurrentIntegrationCriterion CurrentMassSealed CurrentMassBasic
  NormalisedCurrentSealed CurrentRadonSupport IntegralCurrentClassesUP
  IntegralCurrentInclusions RectifiableCurrentBasic
  CompactSupportFunctionUP MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic RadonWeightedPushforwardIntegral
  SummableRealFunctionUP RealIntegralFunctionalUP
  ExtendedRealOrderLimit RealErrorOrderLimit
  FlatChainsModNuMass FlatChainsModNuBoundaryApprox FlatChainsModNuRealLimits
  FlatChainsModNuWeakVariation FlatChainsModNuVariationMeasure
  FlatChainsModNuVariationUnique FlatChainsModNuVariationClosed
  FlatChainsModNuSplit DeformationTheoremTranslation
  NuDeformationTranslationVariation NuDeformationWeightedConvergenceApprox.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuDeformationWeightedConvergenceCurrent.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu m).
Local Notation repr :=
  (@is_integration_representable_current R h2 n m Full hFull).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation realf := real_total_integrand.

(** Source for [compact_test_on_full_domain]: Federer 4.2.26, p. 431,
    compact tests retain their full-domain support. *)
Local Lemma compact_test_on_full_domain (f : E -> R) :
  compactly_supported_continuous_functions f ->
  @compactly_supported_continuous_functions R UT (fun z => f (set_val z)).
Proof.
move=> [hCont hC]; split.
  move=> z; exact: (@continuous_comp UT E (real_line_metric R)
    set_val f z (@deformation_domain_val_continuous R n z) (hCont (set_val z))).
pose S := @real_function_support R E f.
have hImage : compact ((fun x : E => (x : XT)) @` S).
  apply: continuous_compact _ hC.
  exact: continuous_subspaceT (@euclidean_distribution_inner_to_norm R n).
have eImage : ((fun x : E => (x : XT)) @` S) = S.
  apply/seteqP; split=> [x [y hy <-]|x hx]; first exact: hy.
  by exists x.
rewrite eImage in hImage.
have hPre := @set_type_compact_preimage XT Full S hImage (fun _ _ => I).
have hClosed : closed ((set_val : UT -> E) @^-1` S).
  apply: preimage_closed (@real_function_support_closed R E f) => x _.
  exact: (@deformation_domain_val_continuous R n x).
apply: (@real_function_compact_support_in_closed_set R UT _ _ hPre hClosed).
move=> x hx; exact: real_function_zero_off_support hx.
Qed.

Variable K : smooth_compact_set hNX Full.
Variable T : C.
Variable Rs : nat -> C.
Variable hR : forall i, repr (Rs i).
Hypothesis hT : @is_integral_flat_current R h2 n Full hFull m T.
Hypothesis hTK : forall x, spt T x ->
  norm_domain_interior NX (smooth_compact_carrier K) x.
Hypothesis hApprox : @nu_approximating_sequence R h2 n Full hFull nu K m T Rs.
Hypothesis hF : (Mnu T < +oo)%E.
Local Notation var i := (@deformation_variation R h2 n m (Rs i) (hR i)).
Local Notation varU i := (@NormalisedCurrent.measure R h2 n m Full hFull
  (Rs i) (hR i)).
Local Notation varNu := (@nu_deformation_variation R h2 n nu m T).

(** Source for [nu_deformation_ordinary_variations_weak_limit]:
    the actual weak convergence of Federer 4.2.26, p. 427,
    transferred by the full-domain inclusion used in 4.2.7. *)
Lemma nu_deformation_ordinary_variations_weak_limit :
  @nu_deformation_compact_measure_limit R n (fun i => var i) varNu.
Proof.
move=> f hf.
pose fU (z : UT) := f (set_val z).
have hfU := compact_test_on_full_domain hf.
have eVar := @nu_variationE R h2 n Full hFull nu K m T Rs
  hR hT hF hTK hApprox.
have [hm [_ [hMeasureF _]]] :=
  @federer_4_2_26_variation_measure_total R h2 n Full hFull nu K m T Rs
    hR hT hTK hApprox hF.
exists (fun i => nu_variation_daniell hR i fU),
  (nu_weak_variation_limit hR fU); split.
  move=> i; have hI := nu_variation_daniell_laws hR i hfU.
  exact: ((@real_total_pushforward_integral_iff R UT E (varU i)
    (nu_variation_measure hR i) set_val f hI.1 _).1 hI).
split.
  have hI := hMeasureF fU hfU.
  rewrite /nu_deformation_variation eVar.
  exact: ((@real_total_pushforward_integral_iff R UT E _ hm
    set_val f hI.1 _).1 hI).
apply: real_error_extended_order_limit.
exact: (nu_weak_variation_limit_eps hR hT hTK hApprox hF hfU).
Qed.

(** Source for [nu_deformation_ordinary_variations_total_limit]:
    the total variations are the masses, so their convergence
    is the defining mass convergence of the approximating
    sequence in Federer 4.2.26, p. 426. *)
Lemma nu_deformation_ordinary_variations_total_limit :
  extended_order_limit (fun i => var i setT) (varNu setT).
Proof.
have eVar : (fun i => var i setT) = (fun i => M (Rs i)).
  apply: funext=> i; exact: deformation_variation_total.
rewrite eVar (@nu_deformation_variation_laws R h2 n nu m T hT hF).2.2.
have eR i : M (Rs i) = (fine (M (Rs i)))%:E.
  have hFin := rectifiable_current_finite_mass
    (integral_current_is_rectifiable_supported (hApprox.1 i)).
  by rewrite fineK // ge0_fin_numE ?current_mass_nonnegative.
have eT : Mnu T = (fine (Mnu T))%:E.
  by rewrite fineK // ge0_fin_numE ?nu_mass_ge0.
have eSeq : (fun i => M (Rs i)) = (fun i => (fine (M (Rs i)))%:E).
  exact: (funext eR).
rewrite eSeq eT; apply: real_error_extended_order_limit.
have hUp := hApprox.2.2.2.1; have hLow := hApprox.2.2.2.2.
rewrite eT in hUp hLow.
exact: (nu_fine_eventual_limit hUp hLow).
Qed.

(** Source for [nu_deformation_variation_carried]: the modular
    variation of 4.2.26, p. 427, is carried by the approximants'
    compact K. The weak lower bound on its open complement
    gives the assertion from the common support in p. 426. *)
Lemma nu_deformation_variation_carried :
  measure_almost_everywhere varNu (smooth_compact_carrier K).
Proof.
pose B := [set z : UT | ~ smooth_compact_carrier K (set_val z)].
have hOpenK : @open XT (~` smooth_compact_carrier K).
  rewrite openC.
  exact: (compact_closed (@metric_hausdorff R XT)
    (smooth_compact_is_compact K)).
have hOpenB : open B :=
  ((@continuousP UT XT set_val).1 (@set_type_val_continuous XT Full)) _ hOpenK.
have hZero i : varU i B = 0%E.
  apply: (measure_null_subset (nu_variation_measure hR i) _
    (@current_radon_outside_support_null R h2 n m Full hFull (Rs i) (hR i))).
  move=> z hz hs; apply: hz.
  exact: (rectifiable_current_support
    (integral_current_is_rectifiable_supported (hApprox.1 i)) hs).
have eVar := @nu_variationE R h2 n Full hFull nu K m T Rs
  hR hT hF hTK hApprox.
change (@nu_variation R h2 n Full hFull nu m T B = 0%E).
have [hm _] := @nu_variation_total R h2 n Full hFull nu m T hT hF.
apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT eVar.
apply/lee_addgt0Pr => e he; rewrite add0e.
have [N hN] := @nu_variation_open_eventual R h2 n Full hFull nu K m T Rs
  hR B e hT hTK hApprox hF hOpenB he.
by have := hN N (leqnn N); rewrite hZero add0e.
Qed.
End NuDeformationWeightedConvergenceCurrent.
