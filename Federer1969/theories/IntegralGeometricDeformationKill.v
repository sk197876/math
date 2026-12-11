(** Federer (1969), 4.2.13, p. 410: two parts of the proof of Lemma 4.2.13
    for the transported weight v(x) = u_m(a + phi(x))/n and map
    f(x) = phi^-1(sigma_m(a + phi(x))) of IntegralGeometricDeformationMap.v,
    where phi(x) = eps^-1 t(x):
    - "X = (sigma_m o tau_a)#[(t#T) restricted {x : v(x) > r} n t(E)]
      = 0, by 4.2.3, because spt X is contained in
      sigma_m[tau_a(t(E)) n dmn sigma_m]", a set of H^m measure 0; here
      the set is phi^-1[sigma_m{y : y in a + phi(E), u_m(y) > 0}];
    - the integrand estimate
        |x - f(x)| v(x)^-p <= 2 n^(1/2) eps n^p u_l(a + phi(x))^-p
      for l <= m and ||P|| almost all x, from
      "|sigma_m[tau_a(x)] - x| <= 2n" (p. 410; here 2 n^(1/2) eps) and
      v^-p = n^p (u_m o tau_a o phi)^-p; it gives the estimates of M(S)
      and of the second summand in the estimate of M(R). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm InnerNormInequalities HilbertFormCompactness
  InnerMetric GrassmannAbbreviations EuclideanInnerProduct LipschitzUP
  LipschitzBasic NormOpenDomainLaws CurrentDomain CurrentSpaces
  CurrentBoundary CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMassSealed CurrentMassBasic CurrentMassRepresentation
  NormalCurrentsUP FlatCurrentsUP IntegralCurrentInclusions
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentSlicesUP CurrentOpenRestriction
  CurrentFlatLipschitzPushforwardUP CurrentFlatLipschitzPushforwardSealed
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostUP
  MeasureAlmostBasic DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureIntegralUP MeasureDensity
  MeasureIntegralBounds
  SummableRealFunctionUP PartialExtendedOrderLoci
  MeasureUpperIntegralMonotone MeasureUpperIntegralScale HausdorffMeasure
  NullLipschitzArea AffineSubspaceSpace FlatBoxRigidityNull CubicalSkeleton
  CubicalRetraction CubicalRetractionSymmetry AdmissibleDeformationUP
  AdmissibleDeformationImage AdmissibleDeformationSuperlevel
  AdmissibleDeformationPushforward DeformationTheoremWeight
  IntegralGeometricDeformationMap IntegralGeometricDeformationChoice.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralGeometricDeformationKill.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation spt p P := (@current_support R h2 n Full hFull p P).
Local Notation rep p T :=
  (@is_integration_representable_current R h2 n p Full hFull T).
Local Notation mu p T hR :=
  (@NormalisedCurrent.measure R h2 n p Full hFull T hR).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n).

(** Source for [integral_geometric_restriction_support_closed]: Federer
    4.2.13, p. 410, "spt X is contained in sigma_m[tau_a(t(E)) n
    dmn sigma_m]": the restriction of P to a ||P|| measurable set A
    contained in a closed set K has support in K, because every test
    form supported in R^n ~ K vanishes on P restricted to A (4.1.7,
    p. 356).  Supporting lemma. *)
Lemma integral_geometric_restriction_support_closed p (P : C p)
    (hR : rep p P) (K : set XT) (A : set UT)
    (hA : measure_measurable (mu p P hR) A) :
  closed K -> A `<=` [set z : UT | K (set_val z)] ->
  spt p (@current_measurable_restriction R h2 n p Full hFull P hR A hA)
    `<=` K.
Proof.
move=> hK hAK x hx; apply: contrapT=> hxK; apply: hx.2.
exists (~` K); split; last exact: hxK.
split; first exact: closed_openC.
move=> phi hPhi.
apply: current_measurable_restriction_test_outside=> z hz hAz.
exact: (hPhi _ hz) (hAK z hAz).
Qed.

Variables g gi : Hom X X.
Hypothesis hg : forall x, NX (g x) = NX x.
Hypothesis hgi : forall x, NX (gi x) = NX x.
Hypothesis hgK : cancel g gi.
Hypothesis hgiK : cancel gi g.
Variable eps : R.
Hypothesis heps : 0 < eps.
Variable a : X.
Variable k : nat.
Hypothesis hkn : (k < n)%N.
Local Notation Phi := (integral_geometric_chart g eps).
Local Notation Psi := (integral_geometric_unchart gi eps).
Local Notation v := (integral_geometric_weight g eps a k).
Local Notation F := (integral_geometric_retraction g gi eps a k).
Local Notation hv := (integral_geometric_weight_admissible hg heps a hkn).
Local Notation hF :=
  (integral_geometric_retraction_admissible hg hgi hgK hgiK heps a hkn).
Local Notation U r := (@current_slice_strict_superlevel R n Full v r).

(** Source for [integral_geometric_image_killed]: Federer 4.2.13,
    p. 410: "For each r > 0 ... X = (sigma_m o tau_a)#[(t#T) restricted
    {x : v(x) > r} n t(E)] = 0, by 4.2.3, because spt X is contained
    in sigma_m[tau_a(t(E)) n dmn sigma_m]", where this set has H^m
    measure 0 by the choice of a.  With the transported maps the set is
    phi^-1[sigma_m(S_a)], S_a = {y : y in a + phi(K), u_m(y) > 0}; it
    is H^m null because H^m(sigma_m(S_a)) = 0 and phi^-1 is Lipschitzian
    (2.10.11, p. 176).  The image is flat with finite mass (4.2.2,
    p. 397), and it is carried by finitely many m dimensional affine
    subspaces because K is bounded (4.2.5, p. 402); the first
    proposition of 4.2.3, p. 399, applies.  The degree of T is the
    index k of sigma_k. *)
Lemma integral_geometric_image_killed (K : set XT) (T : C k)
    (hAd : is_admissible_degree_current v T) (r : R) (A : set UT)
    (hA : measure_measurable (mu k T hAd.1.1.1) A) :
  compact K ->
  @hausdorff_measure R E k (sigma k @` [set y |
    (exists2 e, K e & a + Phi e = y) /\ 0 < u k y]) = 0 ->
  0 < r -> A `<=` U r `&` [set z : UT | K (set_val z)] ->
  @admissible_image R h2 n n v hv F hF k
    (@current_measurable_restriction R h2 n k Full hFull T hAd.1.1.1 A hA)
    = 0.
Proof.
move=> hK hH hr hAB.
have hAr : A `<=` U r := fun z hz => (hAB z hz).1.
have hAK : A `<=` [set z : UT | K (set_val z)] := fun z hz => (hAB z hz).2.
have [hFl _] := admissible_restriction_flat_mass (hN := hAd.1) hA.
have hSW : spt k (@current_measurable_restriction R h2 n k Full hFull T
    hAd.1.1.1 A hA) `<=` admissible_domain v.
  move=> x /(admissible_restriction_support_level hv (hAd := hAd) hAr) hx.
  exact: lt_le_trans hr hx.
have hWf := admissible_restriction_flat hv hFl hSW.
have hSK := integral_geometric_restriction_support_closed (hA := hA)
  (compact_closed (@metric_hausdorff R XT) hK) hAK.
have [rho hrho] := admissible_compact_norm_bound hK.
have [q [P [hP hPF]]] :=
  integral_geometric_retraction_planes hg hgiK heps a hkn rho.
apply: (federer_4_2_3_1 hP).
- rewrite (admissible_image_value hF hWf).
  exact: (CurrentFlatLipschitzPushforward.laws _ _ _ _ _ _ _ _ _ _ _ _ _
    _).1.
- apply: le_lt_trans (admissible_restriction_image_mass hv hF (hAd := hAd)
    hA hr hAr) _.
  apply: le_lt_trans (admissible_density_total hAd).2.
  exact: (measure_mono (admissible_density_measure hv hAd) (@subsetT _ A)).
- have [L [_ hL]] := integral_geometric_unchart_inner_lipschitz hgi heps.
  have h0 := null_hausdorff_lipschitz_image hL hH.
  apply: (measure_null_subset (@hausdorff_measure_is_measure R E k) _ h0).
  move=> y /(admissible_image_support hWf) [x [hxW hxs] <-].
  exists (sigma k (a + Phi x)); last by [].
  exists (a + Phi x)=> //; split; first by exists x=> //; exact: hSK.
  rewrite -(integral_geometric_weight_pos g eps a hkn x); exact: hxW.
- move=> y /(admissible_image_support hWf) [x [hxW hxs] <-].
  have [i hi] := hPF x (hrho x (hSK x hxs)) hxW.
  by exists i.
Qed.

(** Source for [integral_geometric_displacement_integral]: Federer
    4.2.13, p. 410: the integrals ||T||(|id - f| v^-m) and
    ||dT||(|id - f| v^(1-m)) bounding M(S) and the second summand of
    M(R) (4.2.2, p. 397) are estimated through
    "|sigma_m[tau_a(x)] - x| <= 2n" (here |x - f(x)| <= 2 n^(1/2) eps)
    and v^-p = n^p (u_m o tau_a o phi)^-p <= n^p (u_l o tau_a o phi)^-p
    for l <= m, almost everywhere with respect to ||P|| (4.2.6,
    p. 403). *)
Lemma integral_geometric_displacement_integral l p (P : C p)
    (hR : rep p P) :
  (l <= k)%N -> @cubical_unit_cube R n a ->
  mu p P hR [set z : UT | u l (a + Phi (set_val z)) = 0] = 0%E ->
  (measure_upper_integral (mu p P hR)
    (real_total_integrand (fun z : UT =>
      (NX (set_val z - F (set_val z)) *
        admissible_weight_power v p (set_val z))%R)) <=
    (2 * Num.sqrt n%:R * eps * n%:R ^+ p)%:E *
      admissible_weight_integral (fun y => u l (a + Phi y)) hR p)%E.
Proof.
move=> hlk ha h0.
have hm : is_measure (mu p P hR) := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull P hR)).
have hn0 : (0 < n)%N := leq_ltn_trans (leq0n k) hkn.
have hc : 0 < 2 * Num.sqrt n%:R * eps * n%:R ^+ p.
  by rewrite !mulr_gt0 ?exprn_gt0 ?sqrtr_gt0 ?ltr0n.
rewrite /admissible_weight_integral -(measure_upper_integral_positive_scale
  hm _ hc).
apply: (measure_upper_integral_monotone hm).
rewrite /measure_almost_everywhere; apply: (measure_null_subset hm _ h0).
move=> z hz /=; apply: contrapT=> hne; apply: hz.
have hpos : 0 < u l (a + Phi (set_val z)).
  rewrite lt0r; apply/andP; split; first by apply/eqP.
  by have /andP [] := federer_4_2_6_weight_bounds l (a + Phi (set_val z)).
have hposk : 0 < u k (a + Phi (set_val z)).
  exact: lt_le_trans hpos (cubical_retraction_weight_le _ hlk).
have hv0 : 0 < v (set_val z).
  by rewrite (integral_geometric_weight_pos g eps a hkn).
have hd := integral_geometric_retraction_displacement hgi hgK heps hkn hv0 ha.
exists (NX (set_val z - F (set_val z)) *
  admissible_weight_power v p (set_val z))%:E.
exists ((2 * Num.sqrt n%:R * eps * n%:R ^+ p)%:E *
  (admissible_weight_power (fun y => u l (a + Phi y)) p (set_val z))%:E)%E.
split; first exact/real_total_integrand_graph.
split.
  exists (admissible_weight_power (fun y => u l (a + Phi y)) p (set_val z))%:E.
  by split=> //; exact/real_total_integrand_graph.
rewrite -EFinM lee_fin.
have -> : 2 * Num.sqrt n%:R * eps * n%:R ^+ p *
    admissible_weight_power (fun y => u l (a + Phi y)) p (set_val z) =
  2 * Num.sqrt n%:R * eps * (n%:R ^+ p *
    admissible_weight_power (fun y => u l (a + Phi y)) p (set_val z)).
  by rewrite mulrA.
apply: ler_pM.
- exact: inner_norm_nonnegative.
- rewrite /admissible_weight_power exprn_ge0 // invr_ge0.
  exact: integral_geometric_weight_ge0.
- exact: hd.
- exact: integral_geometric_weight_power_le.
Qed.
End IntegralGeometricDeformationKill.
