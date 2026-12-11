(** Federer (1969), 4.2.14, pp. 410-411: Theorem 4.2.14 by Federer's
    second proof, through 4.2.11-4.2.13.  "If T in F_m(R^n), m > 0,
    M(T) < oo and E c R^n, then I^m_1(E) = 0 implies ||T||(E) = 0."
    "Proof. Since I^m_1 is Borel regular and ||T|| is a Radon measure
    we may assume that E is compact and I^m_1(E) = 0. Then
    Fubini's Theorem implies L^n(E) = 0 and the representation of T
    derived in 4.1.18 reduces our problem to the case when T =
    d(L^n /\ eta). Thus we may also assume that dT = 0 and m < n."
    The remaining case, a normal cycle of degree m < n and a compact E,
    is integral_geometric_null_variation_cycle
    (IntegralGeometricNullVariationCycle.v, which uses 4.2.13).  The
    reduction is spelled out here: 4.1.18 gives T = L^n /\ xi +
    d(L^n /\ eta); ||L^n /\ xi||(E) = 0 because L^n(E) = 0;
    d(L^n /\ eta) is a normal cycle if m < n and vanishes if m = n; the
    two parts are combined by the subadditivity of variation measures
    (CurrentVariationSubadditive.v).  The statement coincides with the
    second corollary of 4.1.21, p. 378
    (current_flat_integral_geometric_null_variation) for U = R^n, where
    the premise E c U is void.  The current-theoretic parts of 4.1.20
    and 4.1.21 are not used; only the measure-theoretic first step of
    the proof of 4.1.20 (a rotation making all coordinate projections
    of E L^m null) enters, through integral_geometric_null_lebesgue. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP RealNormUP NormMetric
  NormDifferentialUP InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  NormOpenDomainLaws InnerOwnNormTopology SmoothCompactSet
  IsotropyGroupTopology TopologicalBorel ContinuousBorelPreimages
  CurrentDomain CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra CurrentMassRepresentation
  CurrentFiniteMassRepresentation CurrentFiniteMassNegation
  CurrentSupportGeometry CurrentBoundarySupport CurrentBoundarySquared
  CurrentAboveDimension NormalCurrentsUP FlatCurrentsUP
  CompactSummableMultivectors CompactSummableMultivectorDensity
  CompactSummableMultivectorSupport CurrentCompactTubeIndex
  CurrentLonePairImageUP CurrentLonePairImageSealed
  CurrentFlatLonePairRepresentation CurrentDensityVariation
  EuclideanOpenDomainMeasure MeasureDensity MeasureDensityNullSets
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic
  MeasureAlmostBasic RadonMeasureUP RadonBorelRegularity
  RadonFiniteInnerRegularity BorelRegularMeasureUP
  EuclideanLebesgueDimensions ExteriorIndices CoordinateProjection
  OrthogonalGroupHaarMeasure EuclideanOrthogonalInvariantMeasures
  EuclideanRectangularAdjoint EuclideanOrthogonalAdjointInverse
  EuclideanEpimorphismNull IntegralGeometricMeasure
  IntegralGeometricNullCoordinateRotation BoundaryRectifiabilityBallSlice
  CurrentVariationSubadditive IntegralGeometricNullVariationCycle.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralGeometricNullVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd j T := (@current_boundary R h2 n j Full hFull T).
Local Notation normal p T := (@is_normal_current R h2 n Full hFull p T).
Local Notation flat p T := (@is_flat_current R h2 n p Full hFull T).
Local Notation rep p T :=
  (@is_integration_representable_current R h2 n p Full hFull T).
Local Notation mu p T hR :=
  (@NormalisedCurrent.measure R h2 n p Full hFull T hR).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation W d :=
  (@compact_summable_multivector_space R h2 n d Full hFull).
Local Notation Dn d xi :=
  (@compact_summable_multivector_current R h2 n d Full hFull xi).

(** Source for [integral_geometric_null_lebesgue]: Federer 4.2.14,
    p. 411, "Then Fubini's Theorem implies L^n(E) = 0": if m <= n and
    I^m_1(A) = 0, then L^n(A) = 0.  Some rotation g makes every
    coordinate projection of g(A) L^m null (the projection equation of
    the proof of 4.1.20, p. 378), and the preimage of an L^m null set
    under the epimorphism p o g is L^n null (3.1.3, p. 213, by
    Fubini's theorem). *)
Lemma integral_geometric_null_lebesgue m (hmn : (m <= n)%N) (A : set X) :
  @integral_geometric_measure R n m hmn 1%E A = 0%E -> Leb A = 0%E.
Proof.
move=> hA.
have [g hg] := integral_geometric_null_coordinate_rotation hA.
have : (0 < #|{: Lambda n m}|)%N by rewrite card_Lambda bin_gt0.
case/card_gt0P=> lam _.
pose f := orthogonal_element_map g.
pose p : {linear X -> R_n R m} := linear_comp
  (GRing.Linear.clone _ _ _ _ (@coordinate_projection R n m lam) _)
  (hom_as_linear f).
have hp : forall y, exists x, p x = y.
  move=> y; exists (euclidean_rectangular_adjoint f
    (@coordinate_injection R n m lam y)).
  apply: (etrans _ (@coordinate_projection_injectionK R n m lam y)).
  exact: (congr1 (@coordinate_projection R n m lam)
    (euclidean_orthogonal_adjoint_cancel_reverse
      (orthogonal_element_orthogonal g) (@coordinate_injection R n m lam y))).
apply: (measure_null_subset (euclidean_lebesgue_is_measure R n) _
  (euclidean_epimorphism_preimage_null hp (hg lam))).
by move=> a ha; exists a.
Qed.

(** Source for [integral_geometric_null_density_variation]: Federer
    4.1.7, p. 358, "||gamma /\ xi|| = gamma /\ ||xi||", with gamma =
    L^n: the variation of L^n /\ xi vanishes on every L^n null set.
    Used in 4.2.14, p. 411, for the summand L^n /\ xi of the
    representation of T derived in 4.1.18. *)
Lemma integral_geometric_null_density_variation d (xi : W d)
    (hR : rep d (Dn d xi)) (A : set UT) :
  Leb (set_val @` A) = 0%E -> mu d (Dn d xi) hR A = 0%E.
Proof.
move=> hA.
rewrite (@current_open_density_variation R h2 n d Full hFull _ _ _ _ _ hR).
apply: (measure_density_null_set
  (proj1 (@euclidean_open_domain_measure_laws R n Full hFull))
  (measure_with_density_laws _ _)).
exact: hA.
Qed.

(** Source for [integral_geometric_null_variation_compact]: Federer
    4.2.14, p. 411, "we may assume that E is compact and I^m_1(E) = 0.
    Then Fubini's Theorem implies L^n(E) = 0 and the representation of
    T derived in 4.1.18 reduces our problem to the case when T =
    d(L^n /\ eta). Thus we may also assume that dT = 0 and m < n."
    Here m = j + 1 and E = K is compact; 4.1.18 gives T = L^n /\ xi +
    d(L^n /\ eta), and the normal cycle d(L^n /\ eta) (zero if
    m = n) is treated by integral_geometric_null_variation_cycle. *)
Lemma integral_geometric_null_variation_compact j (hmn : (j.+1 <= n)%N)
    (T : C j.+1) (hT : rep j.+1 T) (K : set XT) :
  flat j.+1 T -> (M j.+1 T < +oo)%E -> compact K ->
  @integral_geometric_measure R n j.+1 hmn 1%E K = 0%E ->
  mu j.+1 T hT [set z : UT | K (set_val z)] = 0%E.
Proof.
move=> [L hL] hFin hK hK0.
have [v [hv [_ [hOff _]]]] := @current_flat_lone_pair_representation R h2 n
  j.+1 Full hFull L T 1 hL ltr01 (fun _ _ => Logic.I).
pose A := Dn j.+1 v.1.
pose Z := Dn j.+2 v.2.
pose S := bd j.+1 Z.
have hTAS : T = A + S.
  rewrite -hv; exact: (@CurrentLonePair.laws R h2 n j.+1 Full hFull v).
have hAfin : (M j.+1 A < +oo)%E.
  by rewrite /A compact_summable_multivector_current_mass ltry.
have hSfin : (M j.+1 S < +oo)%E.
  have -> : S = T + - A by rewrite hTAS addrC addKr.
  apply: le_lt_trans (current_mass_subadditive _ _) _.
  rewrite (current_finite_mass_negation hAfin).
  exact: (lte_add_pinfty hFin hAfin).
have hA : rep j.+1 A := compact_summable_multivector_current_representable v.1.
have hS : rep j.+1 S := current_finite_mass_representation hSfin.
have hLeb : Leb (set_val @` [set z : UT | K (set_val z)]) = 0%E.
  apply: (measure_null_subset (euclidean_lebesgue_is_measure R n) _
    (integral_geometric_null_lebesgue hK0)).
  by move=> _ [z hz <-].
have hAK : forall hA' : rep j.+1 A,
    mu j.+1 A hA' [set z : UT | K (set_val z)] = 0%E.
  by move=> hA'; exact: (integral_geometric_null_density_variation hA' hLeb).
have hSK : forall hS' : rep j.+1 S,
    mu j.+1 S hS' [set z : UT | K (set_val z)] = 0%E.
  have hcase : (j.+1 < n)%N \/ j.+1 = n.
    by have := hmn; rewrite leq_eqVlt => /orP [/eqP heq|hlt]; [right|left].
  case: hcase => [hlt|heq] hS'.
  - have hbS : bd j S = 0 := current_boundary_squared Z.
    have hSn : normal j.+1 S.
      split; [split|].
      + exact: hS.
      + change (rep j (bd j S)); rewrite hbS.
        apply: current_finite_mass_representation.
        by rewrite current_mass_zero lt0y.
      + exact: (current_support_compact_bound
          (subset_trans
            (@current_boundary_support_subset R h2 n j.+1 Full hFull Z)
            (compact_summable_multivector_current_support hOff))).
    have hK0' : @integral_geometric_measure R n j.+1 (ltnW hlt) 1%E K = 0%E.
      by rewrite (bool_irrelevance (ltnW hlt) hmn).
    exact: (integral_geometric_null_variation_cycle hSn hbS hK hK0' hS').
  - have hZ : Z = 0.
      apply: (@current_above_dimension R h2 n j.+2 _ Full hFull).
      by rewrite -heq ltnSn.
    have hS0 : S = 0 by rewrite /S hZ linear0.
    apply/eqP; rewrite eq_le (measure_nonnegative
      (measurable_restriction_variation_measure hS') _) andbT.
    apply: le_trans (measurable_restriction_variation_le_mass hS' _) _.
    by rewrite hS0 current_mass_zero.
have key : forall (T' : C j.+1) (hT' : rep j.+1 T'), T' = A + S ->
    mu j.+1 T' hT' [set z : UT | K (set_val z)] = 0%E.
  move=> T' hT' hE; subst T'.
  apply/eqP; rewrite eq_le (measure_nonnegative
    (measurable_restriction_variation_measure hT') _) andbT.
  apply: le_trans (current_variation_subadditive hA hS hT' _) _.
  by rewrite hAK hSK adde0.
exact: (key T hT hTAS).
Qed.

(** Source for [integral_geometric_null_variation_for_representation]:
    Federer 4.2.14, pp. 410-411, "If T in F_m(R^n), m > 0, M(T) < oo
    and E c R^n, then I^m_1(E) = 0 implies ||T||(E) = 0", for every
    representability witness hT of T, by the first step of the second
    proof: "Since I^m_1 is Borel regular and ||T|| is a Radon measure we
    may assume that E is compact and I^m_1(E) = 0."  A Borel hull B of E
    with I^m_1(B) = 0 is ||T|| measurable, and the inner regularity of
    ||T|| on B reduces to compact sets. *)
Theorem integral_geometric_null_variation_for_representation m
    (hMN : (m <= n)%N) (T : C m) (hT : rep m T) (E : set X) :
  (0 < m)%N -> flat m T -> (M m T < +oo)%E ->
  @integral_geometric_measure R n m hMN 1%E E = 0%E ->
  mu m T hT [set x : UT | E (set_val x)] = 0%E.
Proof.
case: m hMN T hT => [|j] hMN T hT hm0; first by [].
move=> hFlat hFin hNull.
have hm := measurable_restriction_variation_measure hT.
have hr := distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n j.+1 Full hFull T hT)).
have [B [hEB [hB hMassB]]] := borel_regular_cover
  (@integral_geometric_measure_borel_regular R n j.+1 hMN 1%E (lexx _)) E.
have hBNull : @integral_geometric_measure R n j.+1 hMN 1%E B = 0%E.
  by rewrite -hMassB.
have hBNorm : @borel_set XT B.
  exact: ((@inner_own_norm_borel_iff R X (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) B).1 hB).
have hABorel : borel_set [set x : UT | B (set_val x)].
  exact: (@continuous_borel_preimage UT XT set_val
    (@set_type_val_continuous XT Full) B hBNorm).
have hAMeas : measure_measurable (mu j.+1 T hT) [set x : UT | B (set_val x)].
  exact: (@borel_regular_borel_measurable R UT _ hm
    (radon_borel_regular hm hr) _ hABorel).
have hAFin : (mu j.+1 T hT [set x : UT | B (set_val x)] < +oo)%E.
  apply: le_lt_trans (measure_mono hm (subsetT _)) _.
  by rewrite -(@current_represented_mass_total R h2 n j.+1 Full hFull T hT).
have hAZero : mu j.+1 T hT [set x : UT | B (set_val x)] = 0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative hm _) andbT.
  apply: (radon_finite_measurable_inner_least hm hr hAMeas hAFin)
    => K hK hKA.
  have hKc : compact (set_val @` K).
    exact: (@continuous_compact UT XT set_val K
      (@continuous_subspaceT UT XT K set_val
        (@set_type_val_continuous XT Full)) hK).
  have hK0 : @integral_geometric_measure R n j.+1 hMN 1%E (set_val @` K)
      = 0%E.
    apply: (measure_null_subset
      (@integral_geometric_measure_is_measure R n j.+1 hMN 1%E (lexx _)) _
      hBNull).
    by move=> _ [y hy <-]; exact: (hKA y hy).
  have hsub : K `<=` [set z : UT | (set_val @` K) (set_val z)].
    by move=> y hy; exists y.
  apply: le_trans (measure_mono hm hsub) _.
  by rewrite (integral_geometric_null_variation_compact hT hFlat hFin hKc hK0).
apply: (measure_null_subset hm _ hAZero).
by move=> x hx; exact: (hEB (set_val x) hx).
Qed.

(** Source for [federer_4_2_14]: Federer 4.2.14, pp. 410-411
    (Theorem): "If T in F_m(R^n), m > 0, M(T) < oo and E c R^n, then
    I^m_1(E) = 0 implies ||T||(E) = 0."  Federer's second proof, via
    4.2.11-4.2.13 (integral_geometric_null_variation_for_representation
    and IntegralGeometricNullVariationCycle.v).  The statement coincides
    with the second corollary of 4.1.21, p. 378
    (current_flat_integral_geometric_null_variation in
    CurrentFlatNullVariation.v) for U = R^n: the same argument order,
    the variation ||T|| for the representation derived from M(T) < oo,
    and E an arbitrary subset; the premise E c U of the corollary is
    void here and omitted. *)
Theorem federer_4_2_14 m (hMN : (m <= n)%N) (T : C m)
    (hFinite : (M m T < +oo)%E) (E : set X) :
  (0 < m)%N -> flat m T -> @integral_geometric_measure R n m hMN 1%E E = 0%E ->
  let hT := @current_finite_mass_representation R h2 n m Full hFull T hFinite in
  mu m T hT [set x : UT | E (set_val x)] = 0%E.
Proof.
move=> hm0 hFlat hNull hT.
exact: (integral_geometric_null_variation_for_representation hT hm0 hFlat
  hFinite hNull).
Qed.
End IntegralGeometricNullVariation.
