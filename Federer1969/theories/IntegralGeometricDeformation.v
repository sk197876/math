(** Federer (1969), 4.2.13, p. 410: Lemma 4.2.13.  "If T in N_m(R^n),
    0 < m < n, 0 < eps < oo, E is a compact subset of R^n, and
    I^m_1(E) = 0, then there exist R in N_m(R^n) and S in N_(m+1)(R^n)
    such that T = R + dS,
      eps^(-m-1) M(S) <= 6 n^(2m+1) eps^(-m) M(T),
      eps^(-m) M(R) <= 3 n^(2m) [eps^(-m) ||T||(R^n ~ E)
                                 + eps^(-m+1) M(dT)]."
    Federer reduces to eps = 1 by mu_eps, chooses t in O(n) by 4.2.12
    and a in A = [-1, 1]^n by 4.2.7(2) with k = 3, and sets
      R = f#v(t#T) + H_v(f, tau_a)(t#dT),  S = H_v(f, tau_a)(t#T),
    f = sigma_m o tau_a, v = (u_m o tau_a)/n.  Here the similarity
    phi = mu_(1/eps) o t is put into the maps instead of pushing T
    forward (IntegralGeometricDeformationMap.v): the formal R and S are
    the images of Federer's currents under phi^-1.  The displacement
    bound is 2 n^(1/2) eps instead of Federer's 2n (eps = 1); the
    printed constants follow from n^(1/2) <= n, C(n, k) <= n^k and
    n >= 2.  The degree is m = j + 1 and E is the compact set K. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm InnerNormInequalities HilbertFormCompactness
  InnerMetric GrassmannAbbreviations EuclideanInnerProduct LipschitzUP
  LipschitzBasic NormOpenDomainLaws IsotropyGroupTopology TopologicalBorel
  CurrentDomain CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed CurrentMassBasic
  CurrentMassRepresentation NormalCurrentsUP NormalCurrentBoundary
  FlatCurrentsUP IntegralCurrentInclusions CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentSlicesUP MeasureUP
  MeasureBasic MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureIntegralUP
  MeasureIntegralBounds MeasureSubsetIntegral RestrictedUpperIntegral
  PartialZeroExtension SummableRealFunctionUP HausdorffMeasure
  IntegralGeometricMeasure CubicalSkeleton CubicalRetraction
  CubicalRetractionSymmetry AdmissibleDeformationUP
  AdmissibleDeformationImage AdmissibleDeformationSuperlevel
  AdmissibleDeformationPushforward AdmissibleDeformationCurrentFacts
  DeformationTheoremMass IntegralGeometricDeformationCore
  IntegralGeometricDeformationMap IntegralGeometricDeformationChoice
  IntegralGeometricDeformationRotation IntegralGeometricDeformationKill.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralGeometricDeformation.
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
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd j T := (@current_boundary R h2 n j Full hFull T).
Local Notation normal p T := (@is_normal_current R h2 n Full hFull p T).
Local Notation rep p T :=
  (@is_integration_representable_current R h2 n p Full hFull T).
Local Notation mu p T hR :=
  (@NormalisedCurrent.measure R h2 n p Full hFull T hR).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n).

(** Source for [integral_geometric_constant_chain]: the arithmetic of the
    estimate of M(S) in Federer 4.2.13, p. 410: if
    s <= 2 n^(1/2) eps n^m 3 C(n, m) b, then
    eps^(-m-1) s <= 6 n^(2m+1) eps^(-m) b, because n^(1/2) <= n and
    C(n, m) <= n^m. *)
Lemma integral_geometric_constant_chain m (eps s b : R) :
  (0 < n)%N -> 0 < eps -> 0 <= b ->
  s <= 2 * Num.sqrt n%:R * eps * n%:R ^+ m * (3 * 'C(n, m)%:R) * b ->
  s * (eps ^+ m.+1)^-1 <= 6 * n%:R ^+ (2 * m + 1) * (b * (eps ^+ m)^-1).
Proof.
move=> hn he hb hs.
have he0 : eps != 0 by rewrite gt_eqF.
have hei : 0 <= (eps ^+ m.+1)^-1 by rewrite invr_ge0 exprn_ge0 // ltW.
have ht : 0 <= b * (eps ^+ m)^-1.
  by rewrite mulr_ge0 // invr_ge0 exprn_ge0 // ltW.
apply: le_trans (ler_wpM2r hei hs) _.
have -> : 2 * Num.sqrt n%:R * eps * n%:R ^+ m * (3 * 'C(n, m)%:R) * b *
    (eps ^+ m.+1)^-1 = (eps * eps^-1) *
  (6 * (Num.sqrt n%:R * (n%:R ^+ m * 'C(n, m)%:R)) * (b * (eps ^+ m)^-1)).
  by rewrite (exprS eps m) invfM; ring.
rewrite mulfV // mul1r; apply: (ler_wpM2r ht).
have -> : n%:R ^+ (2 * m + 1) = (n%:R : R) * (n%:R ^+ m * n%:R ^+ m).
  by rewrite addn1 exprS mul2n -addnn exprD.
apply: ler_wpM2l; first exact: ler0n.
apply: ler_pM.
- exact: sqrtr_ge0.
- by rewrite mulr_ge0 ?exprn_ge0 ?ler0n.
- exact: (deformation_sqrt_le R hn).
- apply: ler_wpM2l; first by rewrite exprn_ge0 ?ler0n.
  by rewrite -natrX ler_nat deformation_binomial_le.
Qed.

(** Source for [integral_geometric_constant_boundary]: the arithmetic of
    the estimate of M(R) in Federer 4.2.13, p. 410: if
    s <= n^m 3 C(n, m) b1 + 2 n^(1/2) eps n^(m-1) 3 C(n, m-1) b2, then
    eps^(-m) s <= 3 n^(2m) [eps^(-m) b1 + eps^(-m+1) b2], because
    n^(1/2) <= n, C(n, k) <= n^k and 2 <= n; here m = j + 1 < n. *)
Lemma integral_geometric_constant_boundary j (eps s b1 b2 : R) :
  (j.+1 < n)%N -> 0 < eps -> 0 <= b1 -> 0 <= b2 ->
  s <= n%:R ^+ j.+1 * (3 * 'C(n, j.+1)%:R) * b1 +
    2 * Num.sqrt n%:R * eps * n%:R ^+ j * (3 * 'C(n, j)%:R) * b2 ->
  s * (eps ^+ j.+1)^-1 <=
    3 * n%:R ^+ (2 * j.+1) * (b1 * (eps ^+ j.+1)^-1 + b2 * (eps ^+ j)^-1).
Proof.
move=> hjn he hb1 hb2 hs.
have hn : (0 < n)%N := leq_ltn_trans (leq0n _) hjn.
have hn2 : 2%:R <= n%:R :> R.
  by rewrite ler_nat; apply: leq_ltn_trans hjn.
have he0 : eps != 0 by rewrite gt_eqF.
have hei : 0 <= (eps ^+ j.+1)^-1 by rewrite invr_ge0 exprn_ge0 // ltW.
have ht1 : 0 <= b1 * (eps ^+ j.+1)^-1 by rewrite mulr_ge0.
have ht2 : 0 <= b2 * (eps ^+ j)^-1.
  by rewrite mulr_ge0 // invr_ge0 exprn_ge0 // ltW.
apply: le_trans (ler_wpM2r hei hs) _.
have -> : (n%:R ^+ j.+1 * (3 * 'C(n, j.+1)%:R) * b1 +
    2 * Num.sqrt n%:R * eps * n%:R ^+ j * (3 * 'C(n, j)%:R) * b2) *
    (eps ^+ j.+1)^-1 =
  3 * (n%:R ^+ j.+1 * 'C(n, j.+1)%:R) * (b1 * (eps ^+ j.+1)^-1) +
  (eps * eps^-1) * (3 * (2 * Num.sqrt n%:R * (n%:R ^+ j * 'C(n, j)%:R)) *
    (b2 * (eps ^+ j)^-1)).
  by rewrite (exprS eps j) invfM; ring.
rewrite mulfV // mul1r mulrDr.
have hN0 : (0 : R) <= n%:R ^+ j by rewrite exprn_ge0 ?ler0n.
have hC : forall k, 'C(n, k)%:R <= n%:R ^+ k :> R.
  by move=> k; rewrite -natrX ler_nat deformation_binomial_le.
apply: lerD; apply: (ler_wpM2r _) => //; apply: ler_wpM2l=> //.
- have -> : n%:R ^+ (2 * j.+1) = (n%:R : R) ^+ j.+1 * n%:R ^+ j.+1.
    by rewrite mul2n -addnn exprD.
  by apply: ler_wpM2l; rewrite ?exprn_ge0 ?ler0n ?hC.
- have -> : n%:R ^+ (2 * j.+1) =
      (n%:R : R) * n%:R * (n%:R ^+ j * n%:R ^+ j).
    by rewrite mulnS exprD expr2 mul2n -addnn exprD.
  apply: ler_pM.
  + by rewrite mulr_ge0 ?sqrtr_ge0.
  + by rewrite mulr_ge0 ?ler0n.
  + apply: ler_pM=> //; first exact: sqrtr_ge0.
    exact: (deformation_sqrt_le R hn).
  + by apply: ler_wpM2l.
Qed.

(** Source for [integral_geometric_deformation_estimate]: Federer 4.2.13,
    p. 410, the proof before the constants are simplified: there exist
    R in N_m(R^n) and S in N_(m+1)(R^n) with T = R + dS,
      M(S) <= 2 n^(1/2) eps n^m 3 C(n, m) M(T),
      M(R) <= n^m 3 C(n, m) ||T||(R^n ~ E)
              + 2 n^(1/2) eps n^(m-1) 3 C(n, m-1) M(dT),
    from 4.2.12 (choice of t), 4.2.7(2) with k = 3 (choice of a, applied
    to the transported measures of ||T||, ||T|| restricted to R^n ~ E,
    and ||dT||), the homotopy formula, the first proposition of 4.2.3
    (vanishing of f#[T restricted {v > r} n E]) and the estimates of
    4.2.2, p. 397.  Here m = j + 1. *)
Theorem integral_geometric_deformation_estimate j (T : C j.+1) (K : set XT)
    (eps : R) (hmn : (j.+1 < n)%N) :
  normal j.+1 T -> 0 < eps -> compact K ->
  @integral_geometric_measure R n j.+1 (ltnW hmn) 1 K = 0 ->
  exists (P : C j.+1) (S : C j.+2),
  [/\ normal j.+1 P, normal j.+2 S, T = P + bd j.+1 S,
    (M j.+2 S <= (2 * Num.sqrt n%:R * eps * n%:R ^+ j.+1 *
      (3 * 'C(n, j.+1)%:R))%:E * M j.+1 T)%E &
    forall hR : rep j.+1 T,
    (M j.+1 P <= (n%:R ^+ j.+1 * (3 * 'C(n, j.+1)%:R))%:E *
        mu j.+1 T hR [set z : UT | ~ K (set_val z)] +
      (2 * Num.sqrt n%:R * eps * n%:R ^+ j * (3 * 'C(n, j)%:R))%:E *
        M j (bd j T))%E].
Proof.
move=> hT heps hK hK0.
have hn0 : (0 < n)%N := leq_ltn_trans (leq0n _) hmn.
have [g [gi [hg hgi hgK hgiK hN]]] :=
  integral_geometric_rotation_choice eps (ltn0Sn j) hK hK0.
have hKc : closed K := compact_closed (@metric_hausdorff R XT) hK.
have hBc : closed [set z : UT | K (set_val z)].
  exact: ((@continuous_closedP UT XT set_val).1
    (@set_type_val_continuous XT Full) K hKc).
have hBm (w : rep j.+1 T) :
    measure_measurable (mu j.+1 T w) [set z : UT | K (set_val z)] :=
  current_slice_borel_set_measurable w (closed_borel_set hBc).
have hBc0 := measure_measurable_complement (hBm hT.1.1).
have hR2 := current_measurable_restriction_representable hBc0.
have hT2M := current_measurable_restriction_mass hBc0.
have hT2f := (admissible_restriction_flat_mass (hN := hT) hBc0).2.
have [a [hNa [ha [hTa [hBa [hIT [hIB [h0T2 hIT2]]]]]]]] :=
  integral_geometric_translation_choice hg hgi hgK hgiK heps hR2
    (ltnW hmn) hT hT2f hN.
have hH : @hausdorff_measure R E j.+1 (sigma j.+1 @` [set y |
    (exists2 e, K e & a + integral_geometric_chart g eps e = y) /\
    0 < u j.+1 y]) = 0 := contrapT hNa.
have hTv : is_admissible_current (integral_geometric_weight g eps a j.+1) T.
  split.
    exact: (integral_geometric_degree_admissible hn0 (leqnn _) hTa).
  exact: (integral_geometric_degree_admissible hn0 (leqnSn _) hBa).
have [P [S [hPN hSN hTPS hSM hPM]]] :=
  integral_geometric_deformation_decomposition
    (integral_geometric_weight_admissible hg heps a hmn)
    (integral_geometric_weight_le1 g eps a hmn)
    (integral_geometric_retraction_admissible hg hgi hgK hgiK heps a hmn) hTv.
exists P, S; split=> //.
  apply: le_trans hSM _.
  have hc : (0 <= (2 * Num.sqrt n%:R * eps * n%:R ^+ j.+1)%:E)%E.
    by rewrite lee_fin !mulr_ge0 ?exprn_ge0 ?sqrtr_ge0 ?ler0n // ltW.
  apply: le_trans (integral_geometric_displacement_integral hgi hgK heps hmn
    (leqnn _) ha ((hTa.2 _).1)) _.
  apply: le_trans (lee_wpmul2l hc (hIT _)) _.
  by rewrite muleA -EFinM.
move=> hR; apply: le_trans hPM _; apply: leeD.
  have hpush := integral_geometric_pushforward_killed
    (hv := integral_geometric_weight_admissible hg heps a hmn)
    (hf := integral_geometric_retraction_admissible hg hgi hgK hgiK heps a
      hmn) (hT := hTv) (hBm (admissible_current_degree hTv).1.1.1)
    (fun r A hA hr hAB => integral_geometric_image_killed hg hgi hgK hgiK
      heps hmn hA hK hH hr hAB).
  apply: le_trans hpush _.
  rewrite (Prop_irrelevance (admissible_current_degree hTv).1.1.1 hT.1.1).
  rewrite (Prop_irrelevance hR hT.1.1).
  have hm0 : is_measure (mu j.+1 T hT.1.1) :=
    distribution_representation_measure
      (normalised_distribution_representation_laws
        (@NormalisedCurrent.laws R h2 n j.+1 Full hFull T hT.1.1)).
  rewrite /measure_subset_upper_integral.
  rewrite -(restricted_upper_integral_zero_extension hm0 _ hBc0).
  rewrite -(current_measurable_restriction_variation hR2).
  apply: le_trans (integral_geometric_weight_integral_le hn0 (leqnn _) h0T2)
    _.
  have hc1 : (0 <= (n%:R ^+ j.+1)%:E :> \bar R)%E.
    by rewrite lee_fin exprn_ge0 ?ler0n.
  apply: le_trans (lee_wpmul2l hc1 hIT2) _.
  rewrite hT2M muleA -EFinM; exact: lexx.
apply: le_trans (integral_geometric_displacement_integral hgi hgK heps hmn
  (leqnSn _) ha ((hBa.2 _).1)) _.
have hc0 : (0 <= (2 * Num.sqrt n%:R * eps * n%:R ^+ j)%:E)%E.
  by rewrite lee_fin !mulr_ge0 ?exprn_ge0 ?sqrtr_ge0 ?ler0n // ltW.
apply: le_trans (lee_wpmul2l hc0 (hIB _)) _.
by rewrite muleA -EFinM.
Qed.

(** Source for [federer_4_2_13]: Federer 4.2.13, p. 410 (Lemma): "If
    T in N_m(R^n), 0 < m < n, 0 < eps < oo, E is a compact subset of
    R^n, and I^m_1(E) = 0, then there exist R in N_m(R^n) and S in
    N_(m+1)(R^n) such that T = R + dS,
      eps^(-m-1) M(S) <= 6 n^(2m+1) eps^(-m) M(T),
      eps^(-m) M(R) <= 3 n^(2m) [eps^(-m) ||T||(R^n ~ E)
                                 + eps^(-m+1) M(dT)]."
    Here m = j + 1, E = K, R = P; ||T||(R^n ~ E) is the variation
    measure of T for any representability witness hR, and I^m_1 is
    taken with the proof m <= n obtained from m < n. *)
Theorem federer_4_2_13 j (T : C j.+1) (K : set XT) (eps : R)
    (hmn : (j.+1 < n)%N) :
  normal j.+1 T -> 0 < eps -> compact K ->
  @integral_geometric_measure R n j.+1 (ltnW hmn) 1 K = 0 ->
  exists (P : C j.+1) (S : C j.+2),
  [/\ normal j.+1 P, normal j.+2 S, T = P + bd j.+1 S,
    (M j.+2 S * ((eps ^+ j.+2)^-1)%:E <=
      (6 * n%:R ^+ (2 * j.+1 + 1))%:E *
        (M j.+1 T * ((eps ^+ j.+1)^-1)%:E))%E &
    forall hR : rep j.+1 T,
    (M j.+1 P * ((eps ^+ j.+1)^-1)%:E <=
      (3 * n%:R ^+ (2 * j.+1))%:E *
        (mu j.+1 T hR [set z : UT | ~ K (set_val z)] *
          ((eps ^+ j.+1)^-1)%:E + M j (bd j T) * ((eps ^+ j)^-1)%:E))%E].
Proof.
move=> hT heps hK hK0.
have hn : (0 < n)%N := leq_ltn_trans (leq0n _) hmn.
have [P [S [hPN hSN hTPS hSM hPM]]] :=
  integral_geometric_deformation_estimate hT heps hK hK0.
have [b [hb0 hbE]] := current_finite_mass_value
  (normal_current_flat_finite_mass hT).2.
exists P, S; split=> //.
  have [s [hs0 hsE]] := current_finite_mass_value
    (normal_current_flat_finite_mass hSN).2.
  move: hSM; rewrite hsE hbE -!EFinM !lee_fin=> hSM.
  exact: (integral_geometric_constant_chain hn heps hb0 hSM).
move=> hR.
have [p [hp0 hpE]] := current_finite_mass_value
  (normal_current_flat_finite_mass hPN).2.
have [b2 [hb20 hb2E]] := current_finite_mass_value
  (normal_current_flat_finite_mass (normal_current_boundary hT)).2.
have hm : is_measure (mu j.+1 T hR) := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n j.+1 Full hFull T hR)).
have hx0 := measure_nonnegative hm [set z : UT | ~ K (set_val z)].
have hxT : (mu j.+1 T hR [set z : UT | ~ K (set_val z)] <= M j.+1 T)%E.
  rewrite (current_represented_mass_total hR).
  exact: (measure_mono hm (@subsetT _ _)).
have hxf : mu j.+1 T hR [set z : UT | ~ K (set_val z)] \is a fin_num.
  by rewrite ge0_fin_numE // (le_lt_trans hxT) // hbE ltry.
have [b1 [hb10 hb1E]] : exists b1 : R,
    0 <= b1 /\ mu j.+1 T hR [set z : UT | ~ K (set_val z)] = b1%:E.
  exists (fine (mu j.+1 T hR [set z : UT | ~ K (set_val z)])).
  by split; [exact: fine_ge0 | rewrite fineK].
have hPM' := hPM hR.
rewrite hpE hb1E hb2E -!EFinM -EFinD lee_fin in hPM'.
have hfin :=
  integral_geometric_constant_boundary hmn heps hb10 hb20 hPM'.
rewrite hpE hb1E hb2E; rewrite -lee_fin in hfin; exact: hfin.
Qed.
End IntegralGeometricDeformation.
