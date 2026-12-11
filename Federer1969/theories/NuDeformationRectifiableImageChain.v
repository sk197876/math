(** Federer (1969), 4.2.26, p. 431. The affine deformation chain
    of a rectifiable current, obtained from the cutoff images
    of 4.2.2, p. 397. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness MetricClosedBalls EuclideanNormClosedBalls
  SmoothCompactSet
  CurrentDomain CurrentSpaces CurrentMassSealed CurrentSupportGeometry
  CurrentMeasurableRestriction CurrentSlicesUP CurrentOpenRestriction
  CurrentIntegrationCriterion NormalisedCurrentSealed FlatCurrentsUP
  IntegralCurrentClassesUP RectifiableCurrentBasic CurrentRadonSupport
  AdmissibleDeformationUP AdmissibleDeformationImage
  AdmissibleDeformationImageMass AdmissibleDeformationLimit
  AdmissibleDeformationPushforward
  AdmissibleDeformationChainImage AdmissibleDeformationChainValue
  AdmissibleDeformationChainRectifiableReduction
  AdmissibleDeformationIntervalProductRectifiable
  AdmissibleDeformationRectifiableRestriction
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureDensity
  MeasureIntegralBounds MeasureUpperIntegralMonotone
  MeasureUpperIntegralScale SummableRealFunctionUP
  PartialExtendedArithmetic PartialExtendedOrderLoci
  NuDeformationRectifiableImageCutoffs NuDeformationRectifiableImageWeight
  NuDeformationRectifiableImageLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationRectifiableImageChain.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R k)).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (@setT X).
Local Notation FullY := (@setT Y).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hFullY :=
  (fun (x : Y) (_ : True) => norm_full_domain_interior NY x).
Local Notation UT := (current_domain R n Full).
Local Notation CT := (@current_space R h2 n Full hFull m).
Local Notation p := (1 + m)%N.
Local Notation D := (@current_space R h2 k FullY hFullY p).
Local Notation MY := (@CurrentMass.value R h2 k p FullY hFullY).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation sptY := (@current_support R h2 k FullY hFullY p).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation RectY := (@is_rectifiable_current R h2 k FullY hFullY p).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation W := (admissible_domain u).
Local Notation hW := (@admissible_domain_interior R n u hu).
Local Notation hWFull := (fun (x : X) (_ : W x) => (Logic.I : Full x)).
Local Notation hc := (@admissible_weight_continuous R n u hu).
Variables f g : X -> Y.
Hypothesis hf : is_admissible_function u f.
Hypothesis hg : is_admissible_function u g.
Local Notation chain := (@admissible_chain_image R h2 n k u hu f g hf hg m).
Local Notation hFLocal := (@admissible_function_local R n k u f hf).
Local Notation hGLocal := (@admissible_function_local R n k u g hg).
Local Notation open_trace P :=
  (@current_open_restriction R h2 n m W Full hW hFull hWFull P).
Variable T : CT.
Hypothesis hT : @is_integration_representable_current R h2 n m Full hFull T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation U r := (@current_slice_strict_superlevel R n Full u r).
Local Notation hUr r :=
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc m T hT r).
Local Notation res A hA :=
  (@current_measurable_restriction R h2 n m Full hFull T hT A hA).
Local Notation Tr := (@nu_admissible_rectifiable_cutoff R h2 n m u hu T hT).
Local Notation G := (fun r => chain (Tr r)).
Local Notation w := (fun x => NY (g x - f x) * admissible_weight_power u m x).
Local Notation weight := (real_total_integrand (fun z : UT => w (set_val z))).
Local Notation psi := (measure_with_density mu weight).
Local Notation power := (real_total_integrand (fun z : UT =>
  admissible_weight_power u m (set_val z))).

(** Source for [nu_admissible_rectifiable_deformation_chain]:
    the deformation chain of Federer 4.2.2, p. 397, for the
    rectifiable inputs used in Federer 4.2.26, p. 431. *)
Definition nu_admissible_rectifiable_deformation_chain : D :=
  @admissible_limit R h2 k p FullY hFullY G.

(** Source for [nu_admissible_rectifiable_deformation_chain_normal]:
    on normal admissible inputs the cutoff construction is
    exactly the deformation chain of Federer 4.2.2, p. 397. *)
Lemma nu_admissible_rectifiable_deformation_chain_normal
    (hAd : is_admissible_degree_current u T) :
  nu_admissible_rectifiable_deformation_chain =
    @admissible_degree_deformation_chain R h2 n k u hu f g hf hg m T hAd.
Proof.
rewrite /nu_admissible_rectifiable_deformation_chain
  /admissible_degree_deformation_chain /nu_admissible_rectifiable_cutoff.
by rewrite (Prop_irrelevance hT hAd.1.1.1).
Qed.

(** Source for [nu_admissible_rectifiable_chain_weight_bound]:
    displacement bounds the weighted variation in the affine
    deformation of Federer 4.2.2, pp. 397–398, as used in
    4.2.26, p. 431. *)
Lemma nu_admissible_rectifiable_chain_weight_bound (c : R) :
  mu [set z : UT | u (set_val z) = 0] = 0%E ->
  0 < c ->
  (forall x, W x -> spt T x -> NY (g x - f x) <= c) ->
  (measure_upper_integral mu weight <=
    c%:E * admissible_weight_integral u hT m)%E.
Proof.
move=> hZero hc' hBound.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).
have hOut := @current_radon_outside_support_null R h2 n m Full hFull T hT.
have hNZ : measure_almost_everywhere mu [set z : UT | u (set_val z) <> 0].
  change (mu (~` ~` [set z : UT | u (set_val z) = 0]) = 0%E).
  by rewrite setCK.
have hLe : measure_almost_everywhere mu
    (partial_extended_le_locus weight
      (partial_extended_function_scale c power)).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_and hm hOut hNZ)) => z [hzT hz0].
  have hzW : W (set_val z).
    by rewrite /admissible_domain /= lt_def hu.1 andbT; apply/eqP.
  have hPow : 0 <= admissible_weight_power u m (set_val z).
    by rewrite /admissible_weight_power exprn_ge0 // invr_ge0 hu.1.
  exists (w (set_val z))%:E.
  exists (c%:E * (admissible_weight_power u m (set_val z))%:E)%E.
  split; first exact/real_total_integrand_graph.
  split.
  - exists (admissible_weight_power u m (set_val z))%:E.
    by split; first exact/real_total_integrand_graph.
  rewrite -EFinM lee_fin.
  exact (ler_wpM2r hPow (@hBound (set_val z) hzW hzT)).
apply: le_trans (measure_upper_integral_monotone hm hLe) _.
by rewrite measure_upper_integral_positive_scale.
Qed.

Hypothesis hRect : Rect T.

(** Source for [nu_admissible_rectifiable_chain_cutoff_trace]:
    the original open-domain trace that defines the chain
    images of Federer 4.2.2, p. 397 is rectifiable and flat
    for the inputs to 4.2.26, p. 431. *)
Local Lemma nu_admissible_rectifiable_chain_cutoff_trace r :
  0 < r ->
  @is_flat_current R h2 n m W hW (open_trace (Tr r)) /\
  @is_rectifiable_current R h2 n W hW m (open_trace (Tr r)).
Proof.
move=> hr.
have hSupp := @nu_admissible_rectifiable_cutoff_domain R h2 n m
  u hu T hT r hr.
have hRectCut := @nu_admissible_rectifiable_cutoff_rectifiable R h2 n m
  u hu T hT r hRect.
have [K hK] := @nu_admissible_rectifiable_open_trace R h2 n m
  u hu (Tr r) hRectCut hSupp.
split; last by exists K.
exists K; exact: rectifiable_current_flat_supported hK.
Qed.

(** Source for [nu_admissible_rectifiable_chain_cutoff_rectifiable]:
    the affine chain of a cutoff is rectifiable by the
    cylinder product and Lipschitz image results of Federer
    4.1.14, p. 372 and 4.1.24, p. 380, as used in 4.2.2,
    p. 398, for the inputs to 4.2.26, p. 431. *)
Local Lemma nu_admissible_rectifiable_chain_cutoff_rectifiable r :
  0 < r -> RectY (G r).
Proof.
move=> hr.
have [hFlat hRC] := nu_admissible_rectifiable_chain_cutoff_trace hr.
rewrite (@admissible_chain_image_value R h2 n k u hu f g hf hg m (Tr r)
  hFlat).
exact: (@current_lipschitz_affine_chain_rectifiable R h2 n k W FullY
  hW hFullY f g hFLocal hGLocal m _ hFlat (fun _ _ _ _ => Logic.I)
  (@current_time_product_rectifiable_law_holds R h2 n) hRC).
Qed.

(** Source for [nu_admissible_rectifiable_chain_restriction_mass]:
    the weighted bound on annular restrictions in Federer
    4.2.2, p. 397, for the inputs to 4.2.26, p. 431. *)
Local Lemma nu_admissible_rectifiable_chain_restriction_mass
    (A : set UT) (hA : measure_measurable mu A) (s : R) :
  0 < s -> A `<=` U s -> (MY (chain (res A hA)) <= psi A)%E.
Proof.
move=> hs hAs.
pose P := res A hA.
have hPr := @current_measurable_restriction_representable R h2 n m
  Full hFull T hT A hA.
have [hPF hPM] :=
  @nu_admissible_rectifiable_restriction_flat_mass R h2 n m T hT A hA hRect.
have hPS : spt P `<=` W.
  move=> x hx.
  change (is_true (0 < u x)).
  exact (lt_le_trans hs
    (@nu_admissible_restriction_support_level R h2 n m u hu T hT
      A hA s hAs x hx)).
apply: le_trans (@admissible_chain_image_mass_bound R h2 n k u hu f g hf hg
  m P hPr hPF hPM hPS) _.
by rewrite (@nu_admissible_rectifiable_restriction_weight R h2 n m
  T hT w A hA hPr).
Qed.

(** Source for [nu_admissible_rectifiable_deformation_chain_laws]:
    the mass limit, rectifiability, weighted mass bound and
    support limit of the deformation chain of Federer 4.2.2,
    pp. 397–398, for the inputs to 4.2.26, p. 431. *)
Theorem nu_admissible_rectifiable_deformation_chain_laws :
  mu [set z : UT | u (set_val z) = 0] = 0%E ->
  (admissible_weight_integral u hT m < +oo)%E ->
  @is_admissible_limit R h2 k p FullY hFullY G
    nu_admissible_rectifiable_deformation_chain /\
  RectY nu_admissible_rectifiable_deformation_chain /\
  (MY nu_admissible_rectifiable_deformation_chain <=
    measure_upper_integral mu weight)%E /\
  (forall K : smooth_compact_set hNY FullY,
    (forall r, 0 < r -> sptY (G r) `<=` smooth_compact_carrier K) ->
    sptY nu_admissible_rectifiable_deformation_chain
      `<=` smooth_compact_carrier K).
Proof.
move=> hZero hFin.
have hCompact := rectifiable_current_compact_support hRect.
have [a hA] := admissible_compact_norm_bound hCompact.
have [b hB] := admissible_function_bounded hf a.
have [c hC] := admissible_function_bounded hg a.
pose d := Num.max b c.
pose e := Num.max 1 (d + d).
have he : 0 < e by rewrite /e lt_max ltr01.
have hBC x : W x -> spt T x -> NY (f x) <= d /\ NY (g x) <= d.
  move=> hxW hx; have hfB := hB x hxW (hA x hx).
  have hgC := hC x hxW (hA x hx).
  split; [apply: le_trans hfB _|apply: le_trans hgC _].
  - by rewrite /d le_max lexx.
  by rewrite /d le_max lexx orbT.
have hDisp x : W x -> spt T x -> NY (g x - f x) <= e.
  move=> hxW hx; have [hfx hgx] := hBC _ hxW hx.
  apply: le_trans (real_seminorm_triangle hNY.1 _ _) _.
  rewrite (real_seminorm_negate hNY.1).
  by apply: le_trans (lerD hgx hfx) _; rewrite /e le_max lexx orbT.
have hWFin : (measure_upper_integral mu weight < +oo)%E.
  apply: le_lt_trans (nu_admissible_rectifiable_chain_weight_bound
    hZero he hDisp) _.
  apply: lte_mul_pinfty; rewrite ?lee_fin ?ltW //.
have hPos x : 0 <= w x := @admissible_chain_weight_nonnegative R n k
  u hu f g m x.
have hSub s r : 0 < s -> 0 < r -> chain (Tr s - Tr r) = G s - G r.
  move=> hs hr; exact: (@admissible_chain_image_sub R h2 n k u hu f g hf hg
    m (Tr s) (Tr r) (nu_admissible_rectifiable_chain_cutoff_trace hs).1
      (nu_admissible_rectifiable_chain_cutoff_trace hr).1).
have [hMass hCauchy] := @nu_admissible_rectifiable_image_control R h2 n m
  u hu T hT w hPos hWFin k p chain
  nu_admissible_rectifiable_chain_restriction_mass hSub.
pose K := @Build_smooth_compact_set R Y NY hNY FullY
  (metric_closed_ball (0 : YT) d) (fun _ _ => Logic.I)
  (@euclidean_norm_closed_ball_compact R k (0 : YT) d).
have hSupp r : 0 < r -> sptY (G r) `<=` smooth_compact_carrier K.
  move=> hr.
  apply: (@admissible_chain_image_ball R h2 n k u hu f g hf hg m (Tr r) d
    (nu_admissible_rectifiable_chain_cutoff_trace hr).1) => x hxW hx.
  exact: hBC _ hxW (current_measurable_restriction_support_subset hx).
have [hLimit [hOut _]] :=
  @nu_admissible_rectifiable_limit R h2 k p FullY hFullY K G hCauchy
    nu_admissible_rectifiable_chain_cutoff_rectifiable hSupp.
split; first exact hLimit.
split; first exact hOut.
split.
- apply: (admissible_limit_mass_bound hLimit ltr01) => r hr _.
  exact: hMass r hr.
move=> L hL.
exact: (@nu_admissible_rectifiable_limit R h2 k p FullY hFullY L G hCauchy
  nu_admissible_rectifiable_chain_cutoff_rectifiable hL).2.2.
Qed.
End NuDeformationRectifiableImageChain.
