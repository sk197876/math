(** Federer (1969), 4.2.2, p. 397: the u admissible pushforward
      f_{#u}T = lim_{r->0+} f#(T restricted to U_r),  U_r = {u > r},
    with the estimates
      M[f#(T restricted to U_s) - f#(T restricted to U_r)]
        <= integral over {u < r} of u^-m d||T||   for r > s > 0,
      M(f_{#u}T) <= ||T||(u^-m).
    The density psi = ||T|| restricted with density u^-m (2.4.10) carries
    the estimates.  The limit is obtained from the normal values
    f#(T restricted to U_r), r in a set of full L^1 measure, which lie in
    a fixed closed ball of R^k (AdmissibleDeformationLimit.v). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets finmap reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP NormOpenDomainLaws SmoothCompactSet
  MetricClosedBalls EuclideanNormClosedBalls CompactFiniteCover
  ArchimedeanReciprocal ExtendedRealOrderLimit
  CurrentDomain CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed CurrentMassBasic
  CurrentMassRepresentation NormalCurrentsUP FlatCurrentsUP
  IntegralCurrentInclusions CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentSlicesUP
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureDensity MeasureDensityUP
  MeasureSubsetIntegral RestrictedUpperIntegral MeasureContinuityAbove
  PartialFunctionUP PartialFunctionExtensionality PartialZeroExtension
  PartialZeroExtensionLaws PartialExtendedOrderLoci ExtendedRealOrderTopology
  SummableRealFunctionUP CurrentOpenRestriction AdmissibleDeformationUP
  AdmissibleDeformationImageMass AdmissibleDeformationImage
  AdmissibleDeformationLimit AdmissibleDeformationSuperlevel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleCompactBound.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).

(** Source for [admissible_compact_norm_bound]: a compact subset of
    R^n is bounded, Federer 2.2.3, supporting the bound
    sup{|f(x)| : x in spt T, u(x) > 0} < oo of Federer 4.2.2, p. 398. *)
Lemma admissible_compact_norm_bound (A : set XT) :
  compact A -> exists c : R, forall x, A x -> NX x <= c.
Proof.
move=> hA.
pose B (j : nat) : set XT := [set x | mdist (0 : XT) x < j%:R].
have hBo : forall j, [set: nat] j -> open (B j).
  by move=> j _; exact: metric_open_ball_open.
have hcov : A `<=` \bigcup_(j in [set: nat]) B j.
  move=> x _; have /andP [_ hx] := truncn_itv (mdist_ge0 (0 : XT) x).
  by exists (Num.truncn (mdist (0 : XT) x)).+1=> //; rewrite /B /=.
have [D' hD' hCD'] := compact_open_finite_cover hA hBo hcov.
exists ((\max_(j <- enum_fset D') j)%:R)=> x hx.
have [j hj hxj] := hCD' x hx.
have hNx : mdist (0 : XT) x = NX x.
  change (NX (0 - x) = NX x).
  by rewrite (real_seminorm_subtract hNX.1 0 x) subr0.
rewrite -hNx; apply: ltW (lt_le_trans hxj _); rewrite ler_nat.
exact: (@leq_bigmax_seq _ (enum_fset D') xpredT (fun i => i) j hj isT).
Qed.
End AdmissibleCompactBound.

Section AdmissibleDeformationPushforward.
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
Variable f : X -> Y.
Hypothesis hf : is_admissible_function u f.
Local Notation image := (@admissible_image R h2 n k u hu f hf).
Variable m : nat.
Variable T : C m.
Hypothesis hAd : is_admissible_degree_current u T.
Local Notation hN := hAd.1.
Local Notation hT := hAd.1.1.1.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation U r := (@current_slice_strict_superlevel R n Full u r).
Local Notation hUr r :=
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc m T hT r).
Local Notation Tr r :=
  (@current_measurable_restriction R h2 n m Full hFull T hT (U r) (hUr r)).
Local Notation weight :=
  (real_total_integrand
    (fun z : UT => admissible_weight_power u m (set_val z))).
Local Notation psi := (measure_with_density mu weight).

Let hm : is_measure mu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).

Let hWeightPos :
    measure_almost_everywhere mu (partial_extended_nonnegative_locus weight).
Proof.
apply: (@measure_almost_everywhere_mono R UT mu hm setT _ _
  (measure_almost_everywhere_true hm))=> z _.
exists (admissible_weight_power u m (set_val z))%:E.
split; first exact/real_total_integrand_graph.
by rewrite lee_fin /admissible_weight_power exprn_ge0 // invr_ge0 hu.1.
Qed.

(** Source for [admissible_density_measure]: psi(A) = integral over A of
    u^-m d||T|| is a measure, Federer 2.4.10, p. 85, used in 4.2.2,
    p. 397. *)
Lemma admissible_density_measure : is_measure psi.
Proof. exact: measure_with_density_is_measure hm _ hWeightPos. Qed.

(** Source for [admissible_density_total]: psi(R^n) = ||T||(u^-m) < oo,
    Federer 4.2.2, p. 397. *)
Lemma admissible_density_total :
  psi setT = admissible_weight_integral u hT m /\ (psi setT < +oo)%E.
Proof.
have hE : psi setT = admissible_weight_integral u hT m.
  rewrite (measure_with_density_laws _ _ setT) /measure_subset_upper_integral.
  have -> : partial_function_zero_extension (0 : extended_real_line R)
      setT weight = weight.
    apply: partial_function_graph_extensionality=> x z.
    exact: partial_zero_extension_whole_graph.
  by [].
split=> //; rewrite hE; exact: (hAd.2 hT).2.
Qed.

(** Source for [admissible_restriction_support_level]: if A is contained
    in U_s then spt(T restricted to A) lies in {u >= s}, by 4.1.7,
    p. 356, used in Federer 4.2.2, p. 397. *)
Lemma admissible_restriction_support_level (A : set UT)
    (hA : measure_measurable mu A) (s : R) :
  A `<=` U s ->
  @current_support R h2 n Full hFull m
    (@current_measurable_restriction R h2 n m Full hFull T hT A hA)
    `<=` [set x | s <= u x].
Proof.
move=> hAs x hx; rewrite /=; case: (leP s (u x))=> // hlt.
exfalso; apply: hx.2.
exists [set y | u y < s]; split; last exact: hlt.
split.
- exact ((@continuousP XT (real_line_metric R) _).1 hc _ (@open_lt R s)).
- move=> phi hPhi.
  apply: current_measurable_restriction_test_outside=> z hz hAz.
  have hLower : u (set_val z) < s := hPhi _ hz.
  have := lt_trans hLower (hAs z hAz); by rewrite ltxx.
Qed.

(** Source for [admissible_restriction_image_mass]: for 0 < s and A in
    U_s, M f#(T restricted to A) <= integral over A of u^-m d||T||,
    Federer 4.2.2, p. 397. *)
Lemma admissible_restriction_image_mass (A : set UT)
    (hA : measure_measurable mu A) (s : R) :
  0 < s -> A `<=` U s ->
  (MY m (image (@current_measurable_restriction R h2 n m Full hFull T hT A hA))
    <= psi A)%E.
Proof.
move=> hs hAs.
pose P := @current_measurable_restriction R h2 n m Full hFull T hT A hA.
have hPr : @is_integration_representable_current R h2 n m Full hFull P.
  exact: current_measurable_restriction_representable.
have [hPflat hPmass] := admissible_restriction_flat_mass (hN:=hN) hA.
have hS : @current_support R h2 n Full hFull m P `<=` W.
  move=> x /(admissible_restriction_support_level hAs) hx.
  exact: lt_le_trans hs hx.
have hSflat := @admissible_restriction_flat R h2 n u hu m P hPflat hS.
rewrite (@admissible_image_value R h2 n k u hu f hf m P hSflat).
apply: le_trans (admissible_image_mass_bound hf hPr hPmass hS hSflat) _.
rewrite /admissible_weight_integral.
rewrite (@current_measurable_restriction_variation R h2 n m Full hFull T hT
  A hA hPr).
rewrite (@restricted_upper_integral_zero_extension R UT mu hm A _ hA).
by rewrite (measure_with_density_laws _ _ A).
Qed.

(** Source for [admissible_density_small]: the integral of u^-m
    d||T|| over {0 < u <= r} tends to 0 as r -> 0+, Federer 4.2.2,
    p. 397, by 2.1.3(5), p. 54, for the finite measure psi. *)
Lemma admissible_density_small (e : R) : 0 < e ->
  exists d : R, 0 < d /\ forall r : R, 0 < r -> r < d ->
    (psi (U 0 `&` ~` U r) <= e%:E)%E.
Proof.
move=> he.
have hpm := admissible_density_measure.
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
  apply: le_lt_trans (measure_mono hpm (@subsetT _ (F 0%N)))
    admissible_density_total.2.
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

(** Source for [admissible_superlevel_image_flat]: for r > 0 the
    restriction of T restricted to U_r to {u > 0} is flat, Federer
    4.2.2, p. 397. *)
Lemma admissible_superlevel_image_flat r : 0 < r ->
  @is_flat_current R h2 n m W hW
    (@current_open_restriction R h2 n m W Full hW hFull (fun _ _ => I) (Tr r)).
Proof.
move=> hr.
apply: (@admissible_restriction_flat R h2 n u hu m (Tr r)).
  exact: (admissible_restriction_flat_mass (hN:=hN) (hUr r)).1.
exact: (@admissible_superlevel_domain R h2 n m u hu T hN r hr).
Qed.

(** Source for [admissible_image_difference]: for 0 < s <= r,
    M[f#(T restricted to U_s) - f#(T restricted to U_r)] is at most the
    integral of u^-m d||T|| over {0 < u <= r}, Federer 4.2.2, p. 397. *)
Lemma admissible_image_difference s r : 0 < s -> s <= r ->
  (MY m (image (Tr s) - image (Tr r))%R <= psi (U 0 `&` ~` U r))%E.
Proof.
move=> hs hsr.
have hr : 0 < r := lt_le_trans hs hsr.
have hB : measure_measurable mu (U s `&` ~` U r).
  apply: (measure_measurable_intersection hm (hUr s)).
  exact: measure_measurable_complement (hUr r).
rewrite -(@admissible_image_sub R h2 n k u hu f hf m _ _
  (admissible_superlevel_image_flat hs) (admissible_superlevel_image_flat hr)).
rewrite (@admissible_superlevel_difference R h2 n m u hu T hN s r hsr hB).
apply: le_trans (admissible_restriction_image_mass hB hs (@subIsetl _ _ _)) _.
apply: (measure_mono admissible_density_measure).
by move=> z [hz1 hz2]; split=> //; apply: lt_trans hs hz1.
Qed.

(** Source for [admissible_image_cauchy]: the Cauchy estimate of
    Federer 4.2.2, p. 397, for f#(T restricted to U_r) as r -> 0+. *)
Lemma admissible_image_cauchy (e : R) : 0 < e ->
  exists d : R, 0 < d /\ forall s r : R, 0 < s -> s < d -> 0 < r -> r < d ->
    (MY m (image (Tr s) - image (Tr r))%R <= e%:E)%E.
Proof.
move=> he; have [d [hd hSmall]] := admissible_density_small he.
exists d; split=> // s r hs hsd hr hrd.
case: (leP s r)=> hsr.
  exact: le_trans (admissible_image_difference hs hsr) (hSmall r hr hrd).
rewrite admissible_mass_difference_symmetric.
exact: le_trans (admissible_image_difference hr (ltW hsr)) (hSmall s hs hsd).
Qed.

(** Source for [admissible_image_ball]: a closed ball of R^k containing
    f[spt T cap {u > 0}], Federer 4.2.2, pp. 397-398 (f maps bounded
    sets onto bounded sets). *)
Lemma admissible_image_ball : exists c : R,
  forall x, W x -> @current_support R h2 n Full hFull m T x -> NY (f x) <= c.
Proof.
have [rho hrho] := admissible_compact_norm_bound hN.2.
have [c hc'] := admissible_function_bounded hf rho.
by exists c=> x hx hxT; apply: hc' hx (hrho x hxT).
Qed.

Variable c : R.
Hypothesis hcBall :
  forall x, W x -> @current_support R h2 n Full hFull m T x -> NY (f x) <= c.
Local Notation K := (@Build_smooth_compact_set R Y NY hNY FullY
  (metric_closed_ball (0 : YT) c) (fun _ _ => I)
  (@euclidean_norm_closed_ball_compact R k (0 : YT) c)).

(** Source for [admissible_image_good_radii]: for every d > 0 there is
    r in (0, d) with f#(T restricted to U_r) normal and supported in
    the closed ball K, Federer 4.2.2, pp. 397-398. *)
Lemma admissible_image_good_radii (d : R) : 0 < d ->
  exists r : R, [/\ 0 < r, r < d &
    @normal_currents_supported_in R h2 k FullY hFullY m K (image (Tr r))].
Proof.
move=> hd.
have [r [hr hrd hrN]] := admissible_ae_point_in_interval
  (@admissible_superlevel_normal_ae R h2 n u hu m T hN) hd.
exists r; split=> //; split.
  apply: (@admissible_image_normal R h2 n k u hu f hf m (Tr r) hrN).
  exact: (@admissible_superlevel_domain R h2 n m u hu T hN r hr).
move=> y /(@admissible_image_support R h2 n k u hu f hf m (Tr r)
  (admissible_superlevel_image_flat hr)) [x [hxW hxT] <-].
have hxT' := current_measurable_restriction_support_subset hxT.
rewrite /= /metric_closed_ball /=.
change (NY (0 - f x) <= c).
rewrite (real_seminorm_subtract hNY.1 0 (f x)) subr0.
exact: hcBall hxW hxT'.
Qed.

(** Source for [admissible_image_limit_exists]: existence of
    f_{#u}T = lim_{r->0+} f#(T restricted to U_r) in mass, Federer
    4.2.2, p. 397. *)
Lemma admissible_image_limit_exists :
  exists S : D m, @is_flat_current_supported_in R h2 k m FullY hFullY K S /\
    is_admissible_limit (fun r => image (Tr r)) S.
Proof.
exact: (admissible_limit_exists admissible_image_cauchy
  admissible_image_good_radii).
Qed.
End AdmissibleDeformationPushforward.
