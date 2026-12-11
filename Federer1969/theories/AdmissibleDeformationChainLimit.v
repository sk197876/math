(** Federer (1969), 4.2.2, p. 397: the limit
      H_u(f,g)T = lim_{r->0+} h#([0,1] x (T restricted to U_r)),
    U_r = {u > r}, h the affine homotopy from f to g, with the estimate
      M[h#([0,1] x (T restricted to U_s)) - h#([0,1] x (T restricted to U_r))]
        <= integral over {s < u <= r} of |g - f| u^-m d||T||
    for r > s > 0.  The density chi = ||T|| restricted with density
    |g - f| u^-m (2.4.10) carries the estimates; chi is finite because
    |g - f| <= 2c on spt T cap {u > 0}, where c bounds |f| and |g| there,
    and ||T||(u^-m) < oo.  The limit is obtained from the normal values
    h#([0,1] x (T restricted to U_r)), r in a set of full L^1 measure,
    which lie in a fixed closed ball of R^k (AdmissibleDeformationLimit.v).
    Divergence: Federer integrates over {u < r}; we integrate over
    U_s - U_r = {s < u <= r}, see AdmissibleDeformationPushforwardValue.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP NormOpenDomainLaws SmoothCompactSet
  MetricClosedBalls EuclideanNormClosedBalls ArchimedeanReciprocal
  CurrentDomain CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed CurrentMassBasic
  CurrentMassRepresentation NormalCurrentsUP FlatCurrentsUP
  IntegralCurrentInclusions CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentSlicesUP CurrentRadonSupport
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds MeasureDensity
  MeasureDensityUP MeasureSubsetIntegral RestrictedUpperIntegral
  MeasureContinuityAbove MeasureUpperIntegralMonotone MeasureUpperIntegralScale
  PartialFunctionUP PartialFunctionExtensionality PartialFunctionPostcomposition
  PartialZeroExtension PartialZeroExtensionLaws PartialExtendedOrderLoci
  ExtendedRealOrderTopology SummableRealFunctionUP CurrentOpenRestriction
  AdmissibleDeformationUP AdmissibleDeformationImageMass
  AdmissibleDeformationImage AdmissibleDeformationLimit
  AdmissibleDeformationSuperlevel AdmissibleDeformationPushforward
  AdmissibleDeformationChainImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationChainLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R k)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation UT := (current_domain R n Full).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation D := (fun p => @current_space R h2 k FullY hFullY p).
Local Notation MY := (fun p => @CurrentMass.value R h2 k p FullY hFullY).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation W := (admissible_domain u).
Local Notation hW := (@admissible_domain_interior R n u hu).
Local Notation hc := (@admissible_weight_continuous R n u hu).
Variables f g : X -> Y.
Hypothesis hf : is_admissible_function u f.
Hypothesis hg : is_admissible_function u g.
Variable m : nat.
Local Notation chain := (@admissible_chain_image R h2 n k u hu f g hf hg m).
Variable T : C m.
Hypothesis hAd : is_admissible_degree_current u T.
Local Notation hN := hAd.1.
Local Notation hT := hAd.1.1.1.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation spt := (@current_support R h2 n Full hFull m T).
Local Notation U r := (@current_slice_strict_superlevel R n Full u r).
Local Notation hUr r :=
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc m T hT r).
Local Notation Tr r :=
  (@current_measurable_restriction R h2 n m Full hFull T hT (U r) (hUr r)).
Local Notation weight := (real_total_integrand (fun z : UT =>
  NY (g (set_val z) - f (set_val z)) *
    admissible_weight_power u m (set_val z))).
Local Notation chi := (measure_with_density mu weight).

Let hm : is_measure mu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).

Let hWeightPos :
    measure_almost_everywhere mu (partial_extended_nonnegative_locus weight).
Proof.
apply: (@measure_almost_everywhere_mono R UT mu hm setT _ _
  (measure_almost_everywhere_true hm))=> z _.
exists (NY (g (set_val z) - f (set_val z)) *
  admissible_weight_power u m (set_val z))%:E.
split; first exact/real_total_integrand_graph.
rewrite lee_fin.
exact: (@admissible_chain_weight_nonnegative R n k u hu f g m).
Qed.

(** Source for [admissible_chain_density_measure]: chi(A) = integral
    over A of |g - f| u^-m d||T|| is a measure, Federer 2.4.10, p. 85,
    used in 4.2.2, p. 397. *)
Lemma admissible_chain_density_measure : is_measure chi.
Proof. exact: measure_with_density_is_measure hm _ hWeightPos. Qed.

(** Source for [admissible_chain_density_total]: chi(R^n) =
    ||T||(|g - f| u^-m), Federer 4.2.2, p. 397. *)
Lemma admissible_chain_density_total :
  chi setT = measure_upper_integral mu weight.
Proof.
rewrite (measure_with_density_laws _ _ setT) /measure_subset_upper_integral.
have -> : partial_function_zero_extension (0 : extended_real_line R)
    setT weight = weight.
  apply: partial_function_graph_extensionality=> x z.
  exact: partial_zero_extension_whole_graph.
by [].
Qed.

(** Source for [admissible_chain_restriction_mass]: for 0 < s and A in
    U_s, M h#([0,1] x (T restricted to A)) <= integral over A of
    |g - f| u^-m d||T||, Federer 4.2.2, p. 397. *)
Lemma admissible_chain_restriction_mass (A : set UT)
    (hA : measure_measurable mu A) (s : R) :
  0 < s -> A `<=` U s ->
  (MY (1 + m)%N
    (chain (@current_measurable_restriction R h2 n m Full hFull T hT A hA))
    <= chi A)%E.
Proof.
move=> hs hAs.
pose P := @current_measurable_restriction R h2 n m Full hFull T hT A hA.
have hPr : @is_integration_representable_current R h2 n m Full hFull P.
  exact: current_measurable_restriction_representable.
have [hPflat hPmass] := admissible_restriction_flat_mass (hN:=hN) hA.
have hS : @current_support R h2 n Full hFull m P `<=` W.
  move=> x /(@admissible_restriction_support_level R h2 n u hu m T hAd A hA s
    hAs) hx.
  exact: lt_le_trans hs hx.
apply: le_trans (@admissible_chain_image_mass_bound R h2 n k u hu f g hf hg m
  P hPr hPflat hPmass hS) _.
rewrite (@current_measurable_restriction_variation R h2 n m Full hFull T hT
  A hA hPr).
rewrite (@restricted_upper_integral_zero_extension R UT mu hm A _ hA).
by rewrite (measure_with_density_laws _ _ A).
Qed.

Variable c : R.
Hypothesis hcBall : forall x, W x -> spt x -> NY (f x) <= c /\ NY (g x) <= c.

(** Source for [admissible_chain_density_finite]: ||T||(|g - f| u^-m)
    <= max{1, 2c} ||T||(u^-m) < oo, since |g - f| <= 2c on
    spt T cap {u > 0} and ||T||{u = 0} = 0; Federer 4.2.2, pp. 397-398
    (the constant sup{|g(x) - f(x)| : x in spt T, u(x) > 0} of p. 398). *)
Lemma admissible_chain_density_finite : (chi setT < +oo)%E.
Proof.
rewrite admissible_chain_density_total.
pose c' := Num.max 1 (c + c).
have hc' : 0 < c' by rewrite lt_max ltr01.
pose power := real_total_integrand (fun z : UT =>
  admissible_weight_power u m (set_val z)).
have hPowerPos z : 0 <= admissible_weight_power u m z.
  by rewrite /admissible_weight_power exprn_ge0 // invr_ge0 hu.1.
have hOut := @current_radon_outside_support_null R h2 n m Full hFull T hT.
have hZero : measure_almost_everywhere mu [set z : UT | u (set_val z) <> 0].
  rewrite /measure_almost_everywhere.
  change (mu (~` ~` [set z : UT | u (set_val z) = 0]) = 0%E).
  by rewrite setCK; case: (hAd.2 hT).
have hAE := measure_almost_everywhere_and hm hOut hZero.
have hLe : measure_almost_everywhere mu
    (partial_extended_le_locus weight
      (partial_extended_function_scale c' power)).
  apply: (@measure_almost_everywhere_mono R UT mu hm _ _ _ hAE).
  move=> z [hzT hz0].
  have hzW : 0 < u (set_val z).
    by rewrite lt_def hu.1 andbT; apply/eqP.
  have [hfz hgz] := hcBall hzW hzT.
  exists (NY (g (set_val z) - f (set_val z)) *
    admissible_weight_power u m (set_val z))%:E.
  exists (c'%:E * (admissible_weight_power u m (set_val z))%:E)%E.
  split; first exact/real_total_integrand_graph.
  split.
    exists (admissible_weight_power u m (set_val z))%:E.
    by split; first exact/real_total_integrand_graph.
  rewrite -EFinM lee_fin ler_wpM2r //.
  apply: le_trans (real_seminorm_triangle hNY.1 _ _) _.
  rewrite (real_seminorm_negate hNY.1).
  by apply: le_trans (lerD hgz hfz) _; rewrite le_max lexx orbT.
apply: le_lt_trans (measure_upper_integral_monotone hm hLe) _.
rewrite measure_upper_integral_positive_scale //.
apply: lte_mul_pinfty; rewrite ?lee_fin ?ltW //.
exact: (hAd.2 hT).2.
Qed.

(** Source for [admissible_chain_density_small]: the integral of
    |g - f| u^-m d||T|| over {0 < u <= r} tends to 0 as r -> 0+,
    Federer 4.2.2, p. 397, by 2.1.3(5), p. 54, for the finite
    measure chi. *)
Lemma admissible_chain_density_small (e : R) : 0 < e ->
  exists d : R, 0 < d /\ forall r : R, 0 < r -> r < d ->
    (chi (U 0 `&` ~` U r) <= e%:E)%E.
Proof.
move=> he.
have hpm := admissible_chain_density_measure.
pose t (j : nat) : R := j.+1%:R^-1.
pose F (j : nat) := U 0 `&` ~` U (t j).
have hFm j : measure_measurable chi (F j).
  apply: (measure_with_density_measurable hm hWeightPos).
  apply: (measure_measurable_intersection hm (hUr 0)).
  exact: measure_measurable_complement (hUr (t j)).
have hFdec i j : (i <= j)%N -> F j `<=` F i.
  move=> hij z [h0 hz]; split=> // hzi; apply: hz.
  apply: le_lt_trans _ hzi.
  by rewrite /t lef_pV2 ?posrE ?ltr0n // ler_nat ltnS.
have hF0 : (chi (F 0%N) < +oo)%E.
  apply: le_lt_trans (measure_mono hpm (@subsetT _ (F 0%N)))
    admissible_chain_density_finite.
have [_ [_ hLim]] := measure_continuity_above hpm hFm hFdec hF0.
have hcap : \bigcap_j F j = set0.
  apply/seteqP; split=> // z hz.
  have [h0 _] := hz 0%N I.
  have [j hj] := real_reciprocal_below h0.
  by have [_ hj'] := hz j I; apply: hj'.
rewrite hcap (measure_empty hpm) in hLim.
have heE : (0 < e%:E)%E by rewrite lte_fin.
have [N hN'] := hLim e%:E heE.
exists (t N); split; first by rewrite /t invr_gt0 ltr0n.
move=> r hr hrN.
apply: le_trans (measure_mono hpm _) (ltW (hN' N (leqnn N))).
by move=> z [h0 hz]; split=> // hzN; apply: hz; exact: lt_trans hrN hzN.
Qed.

(** Source for [admissible_chain_image_difference]: for 0 < s <= r,
    M[h#([0,1] x (T restricted to U_s)) - h#([0,1] x (T restricted to
    U_r))] is at most the integral of |g - f| u^-m d||T|| over
    {0 < u <= r}, Federer 4.2.2, p. 397. *)
Lemma admissible_chain_image_difference s r : 0 < s -> s <= r ->
  (MY (1 + m)%N (chain (Tr s) - chain (Tr r))%R <= chi (U 0 `&` ~` U r))%E.
Proof.
move=> hs hsr.
have hr : 0 < r := lt_le_trans hs hsr.
have hB : measure_measurable mu (U s `&` ~` U r).
  apply: (measure_measurable_intersection hm (hUr s)).
  exact: measure_measurable_complement (hUr r).
rewrite -(@admissible_chain_image_sub R h2 n k u hu f g hf hg m _ _
  (@admissible_superlevel_image_flat R h2 n u hu m T hAd _ hs)
  (@admissible_superlevel_image_flat R h2 n u hu m T hAd _ hr)).
rewrite (@admissible_superlevel_difference R h2 n m u hu T hN s r hsr hB).
apply: le_trans (admissible_chain_restriction_mass hB hs (@subIsetl _ _ _)) _.
apply: (measure_mono admissible_chain_density_measure).
by move=> z [hz1 hz2]; split=> //; apply: lt_trans hs hz1.
Qed.

(** Source for [admissible_chain_image_cauchy]: the Cauchy estimate of
    Federer 4.2.2, p. 397, for h#([0,1] x (T restricted to U_r)) as
    r -> 0+. *)
Lemma admissible_chain_image_cauchy (e : R) : 0 < e ->
  exists d : R, 0 < d /\ forall s r : R, 0 < s -> s < d -> 0 < r -> r < d ->
    (MY (1 + m)%N (chain (Tr s) - chain (Tr r))%R <= e%:E)%E.
Proof.
move=> he; have [d [hd hSmall]] := admissible_chain_density_small he.
exists d; split=> // s r hs hsd hr hrd.
case: (leP s r)=> hsr.
  exact: le_trans (admissible_chain_image_difference hs hsr) (hSmall r hr hrd).
rewrite admissible_mass_difference_symmetric.
exact: le_trans (admissible_chain_image_difference hr (ltW hsr))
  (hSmall s hs hsd).
Qed.

Local Notation K := (@Build_smooth_compact_set R Y NY hNY FullY
  (metric_closed_ball (0 : YT) c) (fun _ _ => I)
  (@euclidean_norm_closed_ball_compact R k (0 : YT) c)).

(** Source for [admissible_chain_image_good_radii]: for every d > 0
    there is r in (0, d) with h#([0,1] x (T restricted to U_r)) normal
    and supported in the closed ball K, Federer 4.2.2, pp. 397-398. *)
Lemma admissible_chain_image_good_radii (d : R) : 0 < d ->
  exists r : R, [/\ 0 < r, r < d &
    @normal_currents_supported_in R h2 k FullY hFullY (1 + m)%N K
      (chain (Tr r))].
Proof.
move=> hd.
have [r [hr hrd hrN]] := admissible_ae_point_in_interval
  (@admissible_superlevel_normal_ae R h2 n u hu m T hN) hd.
have hrW := @admissible_superlevel_domain R h2 n m u hu T hN r hr.
exists r; split=> //; split.
  exact: (@admissible_chain_image_normal R h2 n k u hu f g hf hg m (Tr r)
    hrN hrW).
apply: (@admissible_chain_image_ball R h2 n k u hu f g hf hg m (Tr r) c
  (@admissible_superlevel_image_flat R h2 n u hu m T hAd _ hr))=> x hxW hxT.
exact: hcBall hxW (current_measurable_restriction_support_subset hxT).
Qed.

(** Source for [admissible_chain_image_limit_exists]: existence of
    H_u(f,g)T = lim_{r->0+} h#([0,1] x (T restricted to U_r)) in mass,
    Federer 4.2.2, p. 397. *)
Lemma admissible_chain_image_limit_exists :
  exists S : D (1 + m)%N,
    @is_flat_current_supported_in R h2 k (1 + m)%N FullY hFullY K S /\
    is_admissible_limit (fun r => chain (Tr r)) S.
Proof.
exact: (admissible_limit_exists admissible_chain_image_cauchy
  admissible_chain_image_good_radii).
Qed.
End AdmissibleDeformationChainLimit.

(** Source for [admissible_chain_ball]: a closed ball of R^k containing
    f[spt T cap {u > 0}] and g[spt T cap {u > 0}], Federer 4.2.2,
    p. 398 (sup{|g(x) - f(x)| : x in spt T, u(x) > 0} < oo). *)
Lemma admissible_chain_ball (R : realType) (h2 : (1 + 1 : R) != 0) n k
    (u : R_n R n -> R) (f g : R_n R n -> R_n R k)
    (hf : is_admissible_function u f) (hg : is_admissible_function u g) m
    (T : @current_space R h2 n (fun _ => True)
      (fun x _ => norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R n)) x) m)
    (hAd : is_admissible_degree_current u T) :
  exists c : R, forall x, admissible_domain u x ->
    @current_support R h2 n (fun _ => True)
      (fun x _ => norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R n)) x) m T x ->
    inner_norm (@euclidean_inner_productP R k) (f x) <= c /\
    inner_norm (@euclidean_inner_productP R k) (g x) <= c.
Proof.
have [c1 hc1] := admissible_image_ball hf hAd.
have [c2 hc2] := admissible_image_ball hg hAd.
exists (Num.max c1 c2)=> x hxW hxT.
by rewrite !le_max (hc1 x hxW hxT) (hc2 x hxW hxT) orbT.
Qed.
