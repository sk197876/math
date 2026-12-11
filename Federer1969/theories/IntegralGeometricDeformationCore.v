(** Federer (1969), 4.2.13, p. 410: the part of the proof of Lemma 4.2.13
    that uses neither the cubical retractions of 4.2.6 nor integrality;
    it is the core reused by the version modulo nu of 4.2.26.  Let v be an
    admissible weight of 4.2.2, p. 397, with v <= 1.  Proved here:
    - the identity map of R^n is v admissible and id_{#v}T = T for every
      v admissible current T; Federer uses this for sigma_n = id;
    - for every v admissible map f and every v admissible current T of
      positive dimension m, the homotopy formula of 4.2.2 gives
        T = R + dS,  R = f_{#v}T + H_v(f, id)(dT),  S = H_v(f, id)T,
      with R and S normal, M(S) <= ||T||(|id - f| v^-m) and
      M(R) <= M(f_{#v}T) + ||dT||(|id - f| v^(1-m)), Federer p. 410:
      "define R = ..., S = ... and infer the equation T = R + dS from
      the homotopy formula for H_v";
    - if f#(T restricted to A) = 0 for every r > 0 and every ||T||
      measurable set A contained in {v > r} and in a ||T|| measurable set
      B, then M(f_{#v}T) <= integral over the complement of B of
      v^-m d||T||; this is the step "X = ... = 0 ...; accordingly
      M(...) <= ..." of p. 410.
    In 4.2.13 the map f is the conjugate of sigma_m o tau_a by a
    similarity and B is the set E (IntegralGeometricDeformation.v). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm InnerNormInequalities HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct HomSpaceTopology
  EuclideanHomOperator LipschitzUP LipschitzBasic NormOpenDomainLaws
  CurrentDomain CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed CurrentMassBasic
  CurrentMassRepresentation NormalCurrentsUP NormalCurrentLinear
  FlatCurrentsUP IntegralCurrentInclusions CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation
  CurrentMeasurableRestrictionIntersection CurrentSlicesUP
  CurrentSliceFlatLength CurrentOpenRestriction
  CurrentFlatLipschitzPushforwardSealed CurrentFlatIdentityPushforward
  CurrentFlatLipschitzSourceNeighbourhood MeasureUP MeasureBasic
  MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  MeasureContinuityAbove ArchimedeanReciprocal
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureIntegralBounds MeasureDensity
  SummableRealFunctionUP PartialExtendedOrderLoci MeasureIntegralUP
  MeasureSubsetIntegral
  EuclideanLebesgueDimensions CurrentCompactMajorantApproximationUP
  AdmissibleDeformationUP AdmissibleDeformationImageMass
  AdmissibleDeformationImage AdmissibleDeformationLimit
  AdmissibleDeformationSuperlevel AdmissibleDeformationPushforward
  AdmissibleDeformationPushforwardValue AdmissibleDeformationChainValue
  AdmissibleDeformationCurrentFacts AdmissibleDeformationEndpoints.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralGeometricDeformationIdentity.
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
Local Notation spt p P := (@current_support R h2 n Full hFull p P).
Variable v : X -> R.
Hypothesis hv : is_admissible_weight v.
Hypothesis hv1 : forall x, v x <= 1.
Local Notation W := (admissible_domain v).
Local Notation hW := (@admissible_domain_interior R n v hv).
Local Notation hWFull := (fun (x : X) (_ : W x) => I).

(** Source for [integral_geometric_identity_local]: supporting lemma for
    Federer 4.2.13, p. 410 ("sigma_n ... are v admissible", where
    sigma_n is the identity, 4.2.6, p. 403): the identity map of R^n is
    locally Lipschitzian on every subset, in the sense of 4.2.2,
    p. 397. *)
Lemma integral_geometric_identity_local (A : set X) :
  @is_locally_metric_lipschitz R XT XT A (fun x : X => x).
Proof.
apply: metric_lipschitz_is_local.
by exists 1; split=> //; split=> // x y _ _; rewrite mul1r.
Qed.

(** Source for [integral_geometric_identity_operator_norm]: supporting
    lemma for Federer 4.2.13, p. 410 (the condition ||D sigma_n|| <= 1/v
    of 4.2.2, p. 397, for sigma_n = id): the identity linear map has
    operator norm at most 1. *)
Lemma integral_geometric_identity_operator_norm :
  euclidean_operator_norm (hom_of_linear (@idfun X)) <= 1.
Proof.
apply: hom_operator_norm_least=> [//|h].
by rewrite hom_of_linearE mul1r.
Qed.

(** Source for [integral_geometric_identity_differential]: supporting
    lemma for Federer 4.2.13, p. 410 (admissibility of sigma_n = id in
    the sense of 4.2.2, p. 397): the identity map has the identity as
    differential at every interior point of its domain (3.1.1, p. 209). *)
Lemma integral_geometric_identity_differential (A : set X) x :
  norm_domain_interior NX A x ->
  has_norm_differential NX NX A (fun y : X => y) x
    (hom_of_linear (@idfun X)).
Proof.
move=> hx; constructor=> //.
- by exists 1; split=> // h; rewrite hom_of_linearE mul1r.
- move=> e he; exists 1; split=> // h _ _.
  rewrite hom_of_linearE /= addrAC addrK subrr.
  rewrite (inner_norm0 (@euclidean_inner_productP R n)).
  by apply: mulr_ge0; [exact: ltW|exact: inner_norm_nonnegative].
Qed.

(** Source for [integral_geometric_identity_admissible]: the identity
    sigma_n of R^n is v admissible, "sigma_m o tau_a, sigma_n and t#T
    are v = (u_m o tau_a)/n admissible", Federer 4.2.13, p. 410: it is
    Lipschitzian, maps bounded sets onto bounded sets and
    ||D id|| = 1 <= 1/v(x) because v <= 1 (definitions of 4.2.2,
    p. 397). *)
Lemma integral_geometric_identity_admissible :
  @is_admissible_function R n n v (fun x : X => x).
Proof.
split.
- exact: integral_geometric_identity_local.
- by move=> c; exists c=> x _.
- apply: (@measure_almost_everywhere_mono R _ _
    (euclidean_lebesgue_is_measure R n) setT); last first.
    by rewrite /measure_almost_everywhere setCT;
      exact: measure_empty (euclidean_lebesgue_is_measure R n).
  move=> x _ hx; exists (hom_of_linear (@idfun X)); split.
    apply: integral_geometric_identity_differential.
    exact: (admissible_domain_interior hv).
  apply: le_trans integral_geometric_identity_operator_norm _.
  have hpos : 0 < v x := hx.
  by rewrite invf_ge1.
Qed.

Local Notation hid := integral_geometric_identity_admissible.

(** Source for [integral_geometric_identity_image]: the identity maps a
    flat chain P with spt P in {v > 0} onto P, by 4.1.14, p. 371 (the
    image does not depend on the open neighbourhood of spt P used); this
    is sigma_n#P = P for the identity sigma_n in Federer 4.2.13, p. 410. *)
Lemma integral_geometric_identity_image p (P : C p) :
  @is_flat_current R h2 n p Full hFull P -> spt p P `<=` W ->
  @admissible_image R h2 n n v hv (fun x : X => x) hid p P = P.
Proof.
move=> hP hS.
rewrite (admissible_image_flat_value hv hid hP hS).
have hEq := @current_flat_lipschitz_pushforward_open_restriction R h2 n n p
  Full W Full hFull hW hFull (fun _ _ => I) (fun x : X => x) (fun _ _ => I)
  (integral_geometric_identity_local (A := Full)) P hP hS
  (admissible_restriction_flat hv hP hS).
rewrite current_flat_lipschitz_identity_pushforward in hEq.
pose SP := @current_open_restriction R h2 n p W Full hW hFull hWFull P.
have hGen (hL hL' : @is_locally_metric_lipschitz R XT XT W (fun x : X => x))
    (hI hI' : forall x : X, W x -> Full x)
    (hF hF' : @is_flat_current R h2 n p W hW SP) :
  @CurrentFlatLipschitzPushforward.value R h2 n n p W Full hW hFull
    (fun x : X => x) hI hL SP hF =
  @CurrentFlatLipschitzPushforward.value R h2 n n p W Full hW hFull
    (fun x : X => x) hI' hL' SP hF'.
  by rewrite (Prop_irrelevance hL hL') (Prop_irrelevance hI hI')
    (Prop_irrelevance hF hF').
by rewrite [RHS]hEq; apply: hGen.
Qed.

(** Source for [integral_geometric_identity_degree_pushforward]: id_{#v}T
    = T for every current T of degree p satisfying the conditions of
    4.2.2, p. 397, for v: the restrictions of T to {v > r} tend to T in
    mass as r -> 0+, because ||T||{v <= r} -> ||T||{v = 0} = 0 by
    2.1.3(5), p. 54; this is sigma_n#v(t#T) = t#T in Federer 4.2.13,
    p. 410. *)
Lemma integral_geometric_identity_degree_pushforward p (T : C p)
    (hT : is_admissible_degree_current v T) :
  admissible_degree_pushforward hv hid hT = T.
Proof.
rewrite /admissible_degree_pushforward; apply: admissible_limit_eq=> e he.
pose hR := hT.1.1.1.
pose mu := @NormalisedCurrent.measure R h2 n p Full hFull T hR.
have hm : is_measure mu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull T hR)).
pose hc := @admissible_weight_continuous R n v hv.
pose U r := @current_slice_strict_superlevel R n Full v r.
pose hUr r : measure_measurable mu (U r) :=
  @current_slice_strict_superlevel_measurable R h2 n Full hFull v hc p T hR r.
pose t (j : nat) : R := j.+1%:R^-1.
pose F (j : nat) := ~` U (t j).
have hFm j : measure_measurable mu (F j).
  exact: measure_measurable_complement (hUr (t j)).
have hFdec i j : (i <= j)%N -> F j `<=` F i.
  move=> hij z hz hzi; apply: hz; apply: le_lt_trans hzi.
  by rewrite /t lef_pV2 ?posrE ?ltr0n // ler_nat ltnS.
have hF0 : (mu (F 0%N) < +oo)%E.
  apply: le_lt_trans (measure_mono hm (@subsetT _ (F 0%N))) _.
  have := (normal_current_flat_finite_mass hT.1).2.
  by rewrite (current_represented_mass_total hR).
have [_ [_ hLim]] := measure_continuity_above hm hFm hFdec hF0.
have hcap : mu (\bigcap_j F j) = 0%E.
  apply: (measure_null_subset hm _ (hT.2 hR).1)=> z hz /=.
  apply/eqP; rewrite eq_le hv.1 andbT leNgt; apply/negP=> hpos.
  have [j hj] := real_reciprocal_below hpos.
  exact: (hz j I) hj.
rewrite hcap in hLim.
have heE : (0 < e%:E)%E by rewrite lte_fin.
have [N hN] := hLim e%:E heE.
exists (t N); split; first by rewrite /t invr_gt0 ltr0n.
move=> r hr hrN.
have hTrFlat := (admissible_restriction_flat_mass (hN := hT.1) (hUr r)).1.
rewrite (integral_geometric_identity_image hTrFlat
  (admissible_superlevel_domain (hu := hv) (hN := hT.1) hr)).
have hC : measure_measurable mu (~` U r) := measure_measurable_complement
  (hUr r).
have hPair := @current_measurable_restriction_complement_pair R h2 n p Full
  hFull T hR (U r) (~` U r) (hUr r) hC.
rewrite {1}(hPair _); last first.
  move=> z; split=> [hz hn|hz]; first exact: hn hz.
  by apply: contrapT=> hn; exact: hz hn.
rewrite addrAC subrr add0r current_measurable_restriction_mass.
apply: le_trans (measure_mono hm _) (ltW (hN N (leqnn N))).
by move=> z hz hzN; apply: hz; exact: lt_trans hrN hzN.
Qed.

(** Source for [integral_geometric_identity_pushforward]: id_{#v}T = T
    for every v admissible current T, Federer 4.2.13, p. 410
    (sigma_n#v(t#T) = t#T, sigma_n being the identity, 4.2.6, p. 403). *)
Lemma integral_geometric_identity_pushforward p (T : C p)
    (hT : is_admissible_current v T) :
  admissible_pushforward hv hid hT = T.
Proof.
rewrite /admissible_pushforward.
exact: integral_geometric_identity_degree_pushforward.
Qed.
End IntegralGeometricDeformationIdentity.

(** Source for [integral_geometric_rearrange]: supporting identity in an
    abelian group, t - a = b + c implies t = (a + c) + b; it turns the
    homotopy formula into T = R + dS in Federer 4.2.13, p. 410. *)
Lemma integral_geometric_rearrange (V : zmodType) (t a b c : V) :
  t - a = b + c -> t = (a + c) + b.
Proof.
by move=> e; rewrite -[t](subrK a) e addrC [b + c]addrC addrA.
Qed.

Section IntegralGeometricDeformationCore.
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
Local Notation spt p P := (@current_support R h2 n Full hFull p P).
Local Notation mu p T hR :=
  (@NormalisedCurrent.measure R h2 n p Full hFull T hR).
Variable v : X -> R.
Hypothesis hv : is_admissible_weight v.
Hypothesis hv1 : forall x, v x <= 1.
Local Notation W := (admissible_domain v).
Local Notation hid := (@integral_geometric_identity_admissible R n v hv hv1).
Local Notation U r := (@current_slice_strict_superlevel R n Full v r).
Variable f : X -> X.
Hypothesis hf : @is_admissible_function R n n v f.

(** Source for [integral_geometric_deformation_decomposition]: Federer
    4.2.13, p. 410: with R = f#v T + H_v(f, sigma_n)(dT) and
    S = H_v(f, sigma_n)T, sigma_n the identity, "infer the equation
    T = R + dS from the homotopy formula for H_v"; R and S are normal
    (4.2.2, p. 398) and, by the estimates of 4.2.2, p. 397,
      M(S) <= ||T||(|id - f| v^-m),
      M(R) <= M(f#v T) + ||dT||(|id - f| v^(1-m)).
    Direct formalisation of this part of the proof, for an arbitrary
    v admissible map f and m = j + 1 > 0, independent of the
    coefficient group. *)
Theorem integral_geometric_deformation_decomposition j (T : C j.+1)
    (hT : is_admissible_current v T) :
  exists (P : C j.+1) (S : C (1 + j.+1)%N),
  [/\ @is_normal_current R h2 n Full hFull j.+1 P,
    @is_normal_current R h2 n Full hFull (1 + j.+1)%N S,
    T = P + bd j.+1 S,
    (M (1 + j.+1)%N S <=
      measure_upper_integral
        (mu j.+1 T (admissible_current_degree hT).1.1.1)
        (real_total_integrand (fun z : UT =>
          (NX (set_val z - f (set_val z)) *
            admissible_weight_power v j.+1 (set_val z))%R)))%E &
    (M j.+1 P <= M j.+1 (admissible_pushforward hv hf hT) +
      measure_upper_integral
        (mu j (bd j T)
          (admissible_current_degree (admissible_boundary_current hT)).1.1.1)
        (real_total_integrand (fun z : UT =>
          (NX (set_val z - f (set_val z)) *
            admissible_weight_power v j (set_val z))%R)))%E].
Proof.
pose hB := admissible_boundary_current hT.
pose A := admissible_pushforward hv hf hT.
pose S := admissible_deformation_chain hv hf hid hT.
pose Bc := admissible_deformation_chain hv hf hid hB.
have [hAN hSN] := federer_4_2_2_normal hv hf hid hT.
have [_ hBN] := federer_4_2_2_normal hv hf hid hB.
exists (A + Bc), S; split.
- by rewrite -[A]scale1r; exact: normal_current_linear.
- exact: hSN.
- apply: integral_geometric_rearrange.
  have e := federer_4_2_2_homotopy_formula hv hf hid hT.
  by rewrite (integral_geometric_identity_pushforward hv hv1 hT) in e.
- by have [_ _ hM] := federer_4_2_2_deformation_chain hv hf hid hT.
- apply: le_trans (admissible_mass_triangle A Bc) _.
  apply: leeD2l.
  by have [_ _ hM] := federer_4_2_2_deformation_chain hv hf hid hB.
Qed.

(** Source for [integral_geometric_pushforward_killed]: Federer 4.2.13,
    p. 410: "For each r > 0 ... X = (sigma_m o tau_a)#[(t#T) restricted
    {x : v(x) > r} n t(E)] = 0 ...; accordingly
      M((sigma_m o tau_a)#[(t#T) restricted {x : v(x) > r}])
        <= integral over R^n ~ t(E) of v^-m d||t#T||",
    and in the limit r -> 0+ the same bound for M(f#v T) (4.2.2,
    p. 397).  Supporting lemma, for an arbitrary v admissible map f and
    an arbitrary ||T|| measurable set B in place of t(E); the hypothesis
    is that f#(T restricted to A) = 0 whenever A lies in
    {v > r} n B. *)
Theorem integral_geometric_pushforward_killed m (T : C m)
    (hT : is_admissible_current v T) (B : set UT)
    (hB : measure_measurable
      (mu m T (admissible_current_degree hT).1.1.1) B) :
  (forall (r : R) (A : set UT)
      (hA : measure_measurable
        (mu m T (admissible_current_degree hT).1.1.1) A),
    0 < r -> A `<=` U r `&` B ->
    @admissible_image R h2 n n v hv f hf m
      (@current_measurable_restriction R h2 n m Full hFull T
        (admissible_current_degree hT).1.1.1 A hA) = 0) ->
  (M m (admissible_pushforward hv hf hT) <=
    measure_subset_upper_integral
      (mu m T (admissible_current_degree hT).1.1.1) (~` B)
      (real_total_integrand (fun z : UT =>
        admissible_weight_power v m (set_val z))))%E.
Proof.
move=> hkill.
pose hTd := admissible_current_degree hT.
pose hR := hTd.1.1.1.
pose nu := mu m T hR.
have hm : is_measure nu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hR)).
pose weight := real_total_integrand (fun z : UT =>
  admissible_weight_power v m (set_val z)).
have hWeightPos :
    measure_almost_everywhere nu (partial_extended_nonnegative_locus weight).
  apply: (@measure_almost_everywhere_mono R UT nu hm setT _ _
    (measure_almost_everywhere_true hm))=> z _.
  exists (admissible_weight_power v m (set_val z))%:E.
  split; first exact/real_total_integrand_graph.
  by rewrite lee_fin /admissible_weight_power exprn_ge0 // invr_ge0 hv.1.
pose psi := measure_with_density nu weight.
have hpsi : is_measure psi := measure_with_density_is_measure hm hWeightPos.
pose hc := @admissible_weight_continuous R n v hv.
have [hLim _ _ _] := federer_4_2_2_pushforward hv hf hT.
apply: (admissible_limit_mass_bound hLim ltr01)=> r hr _ /=.
pose hUr := @current_slice_strict_superlevel_measurable R h2 n Full hFull v
  hc m T hR r.
have hBc : measure_measurable nu (~` B) := measure_measurable_complement hB.
have hA1 : measure_measurable nu (U r `&` B) :=
  @measure_measurable_intersection R UT nu hm (U r) B hUr hB.
have hA2 : measure_measurable nu (U r `&` ~` B) :=
  @measure_measurable_intersection R UT nu hm (U r) (~` B) hUr hBc.
pose Tr := @current_measurable_restriction R h2 n m Full hFull T hR (U r) hUr.
pose T1 := @current_measurable_restriction R h2 n m Full hFull T hR
  (U r `&` B) hA1.
pose T2 := @current_measurable_restriction R h2 n m Full hFull T hR
  (U r `&` ~` B) hA2.
have hS := @current_measurable_restriction_representable R h2 n m Full hFull
  T hR (U r) hUr.
have hBS := @current_measurable_restriction_set_measurable R h2 n m Full
  hFull T hR (U r) hUr hS B hB.
have hBcS := @current_measurable_restriction_set_measurable R h2 n m Full
  hFull T hR (U r) hUr hS (~` B) hBc.
have hPair := @current_measurable_restriction_complement_pair R h2 n m Full
  hFull Tr hS B (~` B) hBS hBcS.
have e1 := @current_measurable_restriction_intersection R h2 n m Full hFull
  T hR (U r) hUr hS B hB hBS hA1.
have e2 := @current_measurable_restriction_intersection R h2 n m Full hFull
  T hR (U r) hUr hS (~` B) hBc hBcS hA2.
have hsplit : Tr = T1 + T2.
  rewrite /T1 /T2 -e1 -e2; apply: hPair=> z.
  by split=> [hz hn|hz]; [exact: hn hz|apply: contrapT].
have hflat (A : set UT) (hA : measure_measurable nu A) :
    A `<=` U r ->
    @is_flat_current R h2 n m W (@admissible_domain_interior R n v hv)
      (@current_open_restriction R h2 n m W Full
        (@admissible_domain_interior R n v hv) hFull (fun _ _ => I)
        (@current_measurable_restriction R h2 n m Full hFull T hR A hA)).
  move=> hAr; apply: (admissible_restriction_flat hv).
    exact: (admissible_restriction_flat_mass (hN := hTd.1) hA).1.
  move=> x /(admissible_restriction_support_level hv (hAd := hTd) hAr) hx.
  exact: lt_le_trans hr hx.
have e3 : T2 = Tr - T1 by rewrite hsplit addrC addKr.
have hT1 : @admissible_image R h2 n n v hv f hf m T1 = 0.
  exact: (hkill r (U r `&` B) hA1 hr (fun _ hz => hz)).
have hTr : @admissible_image R h2 n n v hv f hf m Tr =
    @admissible_image R h2 n n v hv f hf m T2.
  rewrite e3 (admissible_image_sub hf (hflat _ hUr (fun _ hz => hz))
    (hflat _ hA1 (@subIsetl _ _ _))).
  by rewrite hT1 subr0.
rewrite hTr.
apply: le_trans (admissible_restriction_image_mass hv hf (hAd := hTd) hA2 hr
  (@subIsetl _ _ _)) _.
rewrite -(measure_with_density_laws nu weight (~` B)).
by apply: (measure_mono hpsi)=> z [].
Qed.
End IntegralGeometricDeformationCore.
