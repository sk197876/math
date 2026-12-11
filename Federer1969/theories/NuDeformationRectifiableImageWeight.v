(** Federer (1969), 4.2.26, p. 431. Weighted mass control of the
    two admissible image truncations of 4.2.2, p. 397. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm NormDifferentialUP NormOpenDomainLaws
  CurrentDomain CurrentSpaces CurrentMassSealed NormalisedCurrentSealed
  CurrentIntegrationCriterion CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentSlicesUP
  AdmissibleDeformationUP AdmissibleDeformationLimit
  NuDeformationRectifiableImageCutoffs
  ArchimedeanReciprocal DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic
  MeasureFiniteClosure
  MeasureDensity MeasureDensityUP MeasureDensityMeasurable
  MeasureContinuityAbove MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralBounds MeasureSubsetIntegral RestrictedUpperIntegral
  PartialFunctionUP PartialFunctionExtensionality PartialZeroExtension
  PartialZeroExtensionLaws PartialExtendedOrderLoci ExtendedRealOrderTopology
  SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationRectifiableImageWeight.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation CT := (@current_space R h2 n Full hFull m).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation hc := (@admissible_weight_continuous R n u hu).
Variable T : CT.
Hypothesis hT : @is_integration_representable_current R h2 n m Full hFull T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation U r := (@current_slice_strict_superlevel R n Full u r).
Local Notation hUr r :=
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc m T hT r).
Local Notation res A hA :=
  (@current_measurable_restriction R h2 n m Full hFull T hT A hA).
Local Notation Tr := (@nu_admissible_rectifiable_cutoff R h2 n m u hu T hT).
Variable w : X -> R.
Local Notation weight := (real_total_integrand (fun z : UT => w (set_val z))).
Local Notation psi := (measure_with_density mu weight).
Local Notation hm :=
  (distribution_representation_measure
    (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 n m Full hFull T hT))).

(** Source for [nu_admissible_rectifiable_restriction_weight]:
    the weighted mass of a measurable restriction in Federer
    4.1.7, p. 356, and 4.2.2, p. 397. The two images of
    4.2.26, p. 431, use this formula for the same cutoffs. *)
Lemma nu_admissible_rectifiable_restriction_weight (A : set UT)
    (hA : measure_measurable mu A)
    (hP : @is_integration_representable_current R h2 n m Full hFull
      (res A hA)) :
  measure_upper_integral
    (@NormalisedCurrent.measure R h2 n m Full hFull (res A hA) hP)
    weight = psi A.
Proof.
rewrite (@current_measurable_restriction_variation R h2 n m Full hFull T hT
  A hA hP).
rewrite (@restricted_upper_integral_zero_extension R UT mu hm A _ hA).
by rewrite (measure_with_density_laws _ _ A).
Qed.

(** Source for [nu_admissible_rectifiable_total_weight]:
    the total weighted variation in Federer 4.2.2, p. 397,
    applied to the two images needed for 4.2.26, p. 431. *)
Lemma nu_admissible_rectifiable_total_weight :
  psi setT = measure_upper_integral mu weight.
Proof.
rewrite (measure_with_density_laws _ _ setT) /measure_subset_upper_integral.
have -> : partial_function_zero_extension (0 : extended_real_line R)
    setT weight = weight.
  apply: partial_function_graph_extensionality => x z.
  exact: partial_zero_extension_whole_graph.
by [].
Qed.

Hypothesis hw : forall x, 0 <= w x.
Hypothesis hFinite : (measure_upper_integral mu weight < +oo)%E.
(** Source for [nu_admissible_rectifiable_weight_positive]:
    the nonnegative weight used in 4.2.2, p. 397 and 4.2.26, p. 431
    has the required almost-everywhere nonnegative integrand. *)
Local Lemma nu_admissible_rectifiable_weight_positive :
    measure_almost_everywhere mu (partial_extended_nonnegative_locus weight).
Proof.
apply: (@measure_almost_everywhere_mono R UT mu hm setT _ _
  (measure_almost_everywhere_true hm)) => z _.
exists (w (set_val z))%:E; split; first exact/real_total_integrand_graph.
by rewrite lee_fin; exact: hw.
Qed.
Local Notation hWeightPos := nu_admissible_rectifiable_weight_positive.
Local Notation hPsi :=
  (@measure_with_density_is_measure R UT mu hm weight hWeightPos).

(** Source for [nu_admissible_rectifiable_weight_small]:
    weighted variation on {0 < u <= r} tends to zero as
    r tends to zero from above, Federer 4.2.2, p. 397, by
    continuity from above of the finite weighted measure. *)
Local Lemma nu_admissible_rectifiable_weight_small (e : R) : 0 < e ->
  exists d : R, 0 < d /\ forall r : R, 0 < r -> r < d ->
    (psi (U 0 `&` ~` U r) <= e%:E)%E.
Proof.
move=> he.
pose t (j : nat) : R := j.+1%:R^-1.
pose F (j : nat) := U 0 `&` ~` U (t j).
have hFm j : measure_measurable psi (F j).
  apply: (measure_with_density_measurable hm hWeightPos).
  apply: (measure_measurable_intersection hm (hUr 0)).
  exact: measure_measurable_complement (hUr (t j)).
have hFdec i j : (i <= j)%N -> F j `<=` F i.
  move=> hij z [h0 hz]; split=> // hzi; apply: hz.
  apply: le_lt_trans _ hzi.
  by rewrite /t lef_pV2 ?posrE ?ltr0n // ler_nat ltnS.
have hF0 : (psi (F 0%N) < +oo)%E.
  apply: le_lt_trans (measure_mono hPsi (subsetT (F 0%N))) _.
  by rewrite nu_admissible_rectifiable_total_weight.
have [_ [_ hLim]] := measure_continuity_above hPsi hFm hFdec hF0.
have hcap : \bigcap_j F j = set0.
  apply/seteqP; split=> // z hz.
  have [h0 _] := hz 0%N I.
  have [j hj] := real_reciprocal_below h0.
  by have [_ hj'] := hz j I; apply: hj'.
rewrite hcap (measure_empty hPsi) in hLim.
have heE : (0 < e%:E)%E by rewrite lte_fin.
have [N hN] := hLim e%:E heE.
exists (t N); split; first by rewrite /t invr_gt0 ltr0n.
move=> r hr hrN.
apply: le_trans (measure_mono hPsi _) (ltW (hN N (leqnn N))).
by move=> z [h0 hz]; split=> // hzN; apply: hz; exact: lt_trans hrN hzN.
Qed.

Variables k p : nat.
Local Notation Y := (R_n R k).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation FullY := (@setT Y).
Local Notation hFullY :=
  (fun (x : Y) (_ : True) => norm_full_domain_interior NY x).
Local Notation D := (@current_space R h2 k FullY hFullY p).
Local Notation MY := (@CurrentMass.value R h2 k p FullY hFullY).
Variable image : CT -> D.

(** Source for [nu_admissible_rectifiable_image_control]:
    the mass of each positive cutoff is bounded by the original
    weighted integral, and their images are mass Cauchy.
    This is the estimate of Federer 4.2.2, p. 397, for the two
    rectifiable image constructions in 4.2.26, p. 431. *)
Lemma nu_admissible_rectifiable_image_control :
  (forall (A : set UT) (hA : measure_measurable mu A) (s : R),
    0 < s -> A `<=` U s -> (MY (image (res A hA)) <= psi A)%E) ->
  (forall s r, 0 < s -> 0 < r ->
    image (Tr s - Tr r) = image (Tr s) - image (Tr r)) ->
  (forall r, 0 < r ->
    (MY (image (Tr r)) <= measure_upper_integral mu weight)%E) /\
  (forall e, 0 < e -> exists d, 0 < d /\
    forall s r, 0 < s -> s < d -> 0 < r -> r < d ->
      (MY (image (Tr s) - image (Tr r)) <= e%:E)%E).
Proof.
move=> hMass hSub.
split.
- move=> r hr; rewrite -nu_admissible_rectifiable_total_weight.
  exact: le_trans (@hMass (U r) (hUr r) r hr (fun z hz => hz))
    (measure_mono hPsi (subsetT _)).
have hDiff s r : 0 < s -> s <= r ->
    (MY (image (Tr s) - image (Tr r)) <= psi (U 0 `&` ~` U r))%E.
  move=> hs hsr.
  have hr : 0 < r := lt_le_trans hs hsr.
  have hB : measure_measurable mu (U s `&` ~` U r).
    apply: (measure_measurable_intersection hm (hUr s)).
    exact: measure_measurable_complement (hUr r).
  rewrite -(@hSub s r hs hr).
  rewrite (@nu_admissible_rectifiable_cutoff_difference R h2 n m u hu
    T hT s r hB hsr).
  apply: le_trans (hMass _ hB s hs (@subIsetl _ _ _)) _.
  apply: (measure_mono hPsi).
  by move=> z [hz1 hz2]; split=> //; apply: lt_trans hs hz1.
move=> e he; have [d [hd hSmall]] := nu_admissible_rectifiable_weight_small he.
exists d; split=> // s r hs hsd hr hrd.
case: (leP s r)=> hsr.
  exact: le_trans (hDiff s r hs hsr) (hSmall r hr hrd).
rewrite admissible_mass_difference_symmetric.
exact: le_trans (hDiff r s hr (ltW hsr)) (hSmall s hs hsd).
Qed.
End NuDeformationRectifiableImageWeight.
