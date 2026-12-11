(** Federer (1969), 4.2.2, pp. 396-398: endpoints.  Each endpoint
    restates an assertion of 4.2.2 in terms of the public definitions
    [is_admissible_weight], [is_admissible_function],
    [is_admissible_current], [admissible_pushforward] and
    [admissible_deformation_chain]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws CurrentDomain CurrentSpaces
  CurrentBoundary CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMassSealed NormalCurrentsUP FlatCurrentsUP
  CurrentMeasurableRestriction CurrentSlicesUP MeasureUP MeasureFiniteClosure
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureDensity MeasureSubsetIntegral MeasureIntegralBounds
  SummableRealFunctionUP
  AdmissibleDeformationUP AdmissibleDeformationImage
  AdmissibleDeformationLimit AdmissibleDeformationSuperlevel
  AdmissibleDeformationPushforward AdmissibleDeformationPushforwardValue
  AdmissibleDeformationCurrentFacts AdmissibleDeformationIndependenceWeight
  AdmissibleDeformationIndependence AdmissibleDeformationChainImage
  AdmissibleDeformationChainLimit AdmissibleDeformationChainValue
  AdmissibleDeformationSlice AdmissibleDeformationSliceRadii
  AdmissibleDeformationBoundary AdmissibleDeformationChainIndependenceDomain
  AdmissibleDeformationChainIndependence AdmissibleDeformationHomotopyImage
  AdmissibleDeformationHomotopy AdmissibleDeformationNormalCriterion
  AdmissibleDeformationNormal IntegralCurrentClassesUP
  AdmissibleDeformationRectifiable
  AdmissibleDeformationChainRectifiableReduction
  AdmissibleDeformationChainRectifiable
  AdmissibleDeformationChainRectifiableFull.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationEndpoints.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation UT := (current_domain R n Full).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation MY := (fun p => @CurrentMass.value R h2 k p FullY hFullY).
Local Notation U u r := (@current_slice_strict_superlevel R n Full u r).

(** Source for [federer_4_2_2_boundary_admissible]: "If m > 0, then dT
    is also u admissible", Federer 4.2.2, p. 397. *)
Theorem federer_4_2_2_boundary_admissible (u : X -> R) j (T : C j.+1) :
  is_admissible_current u T ->
  is_admissible_current u (@current_boundary R h2 n j Full hFull T).
Proof. exact: admissible_boundary_current. Qed.

(** Source for [federer_4_2_2_pushforward]: f_{#u}T =
    lim_{r->0+} f#(T restricted to U_r) exists in mass, is a flat chain,
    M(f_{#u}T) <= ||T||(u^-m), and for r >= s > 0
      M[f#(T restricted to U_s) - f#(T restricted to U_r)]
        <= integral over {s < u <= r} of u^-m d||T||,
    Federer 4.2.2, p. 397.  Divergence: Federer prints the domain of
    integration {u < r}; the set U_s - U_r = {s < u <= r} is the correct
    one (the printed bound fails when ||T||{u = r} > 0). *)
Theorem federer_4_2_2_pushforward (u : X -> R) (hu : is_admissible_weight u)
    (f : X -> Y) (hf : is_admissible_function u f) m (T : C m)
    (hT : is_admissible_current u T) :
  let hTd := admissible_current_degree hT in
  let Tr := fun r => @current_measurable_restriction R h2 n m Full hFull T
    hTd.1.1.1 (U u r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u
      (@admissible_weight_continuous R n u hu) m T hTd.1.1.1 r) in
  let image := @admissible_image R h2 n k u hu f hf m in
  [/\ is_admissible_limit (fun r => image (Tr r))
      (admissible_pushforward hu hf hT),
    @is_flat_current R h2 k m FullY hFullY (admissible_pushforward hu hf hT),
    (MY m (admissible_pushforward hu hf hT) <=
      admissible_weight_integral u hTd.1.1.1 m)%E &
    forall s r : R, 0 < s -> s <= r ->
      (MY m (image (Tr s) - image (Tr r))%R <=
        measure_subset_upper_integral
          (@NormalisedCurrent.measure R h2 n m Full hFull T hTd.1.1.1)
          (U u s `&` ~` U u r)
          (real_total_integrand
            (fun z : UT => admissible_weight_power u m (set_val z))))%E].
Proof.
move=> hTd Tr image.
have [hLim hFlat hMass] :=
  @admissible_degree_pushforward_limit R h2 n k u hu f hf m T hTd.
split=> // s r hs hsr.
have hr : 0 < r := lt_le_trans hs hsr.
pose mu := @NormalisedCurrent.measure R h2 n m Full hFull T hTd.1.1.1.
have hm : is_measure mu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hTd.1.1.1)).
have hc := @admissible_weight_continuous R n u hu.
have hB : measure_measurable mu (U u s `&` ~` U u r).
  apply: (measure_measurable_intersection hm
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc m T
      hTd.1.1.1 s)).
  exact: measure_measurable_complement
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc m T
      hTd.1.1.1 r).
rewrite /image -(@admissible_image_sub R h2 n k u hu f hf m _ _
  (@admissible_superlevel_image_flat R h2 n u hu m T hTd s hs)
  (@admissible_superlevel_image_flat R h2 n u hu m T hTd r hr)).
rewrite /Tr (@admissible_superlevel_difference R h2 n m u hu T hTd.1 s r hsr
  hB).
rewrite -(measure_with_density_laws _ _ (U u s `&` ~` U u r)).
exact: (@admissible_restriction_image_mass R h2 n k u hu f hf m T hTd
  _ hB s hs (@subIsetl _ _ _)).
Qed.

(** Source for [federer_4_2_2_pushforward_independent]: "If f, g, T
    are both u and v admissible, then f_{#u}T = f_{#v}T", Federer
    4.2.2, p. 398 (the part concerning f_{#u}). *)
Theorem federer_4_2_2_pushforward_independent (u v : X -> R)
    (hu : is_admissible_weight u) (hv : is_admissible_weight v) (f : X -> Y)
    (hfu : is_admissible_function u f) (hfv : is_admissible_function v f)
    m (T : C m) (hTu : is_admissible_current u T)
    (hTv : is_admissible_current v T) :
  admissible_pushforward hu hfu hTu = admissible_pushforward hv hfv hTv.
Proof. exact: admissible_pushforward_independent. Qed.

(** Source for [federer_4_2_2_deformation_chain]: the u deformation
    chain H_u(f,g)T = lim_{r->0+} h#([0,1] x (T restricted to U_r)),
    h the affine homotopy from f to g, exists in mass, is a flat chain,
    and M[H_u(f,g)T] <= ||T||(|g - f| u^-m), Federer 4.2.2, p. 397. *)
Theorem federer_4_2_2_deformation_chain (u : X -> R)
    (hu : is_admissible_weight u) (f g : X -> Y)
    (hf : is_admissible_function u f) (hg : is_admissible_function u g)
    m (T : C m) (hT : is_admissible_current u T) :
  let hTd := admissible_current_degree hT in
  let Tr := fun r => @current_measurable_restriction R h2 n m Full hFull T
    hTd.1.1.1 (U u r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u
      (@admissible_weight_continuous R n u hu) m T hTd.1.1.1 r) in
  [/\ is_admissible_limit
      (fun r => @admissible_chain_image R h2 n k u hu f g hf hg m (Tr r))
      (admissible_deformation_chain hu hf hg hT),
    @is_flat_current R h2 k (1 + m)%N FullY hFullY
      (admissible_deformation_chain hu hf hg hT) &
    (MY (1 + m)%N (admissible_deformation_chain hu hf hg hT) <=
      measure_upper_integral
        (@NormalisedCurrent.measure R h2 n m Full hFull T hTd.1.1.1)
        (real_total_integrand (fun z : UT =>
          (NY (g (set_val z) - f (set_val z)) *
            admissible_weight_power u m (set_val z))%R)))%E].
Proof.
exact: (@admissible_degree_deformation_chain_limit R h2 n k u hu f g hf hg m T
  (admissible_current_degree hT)).
Qed.

(** Source for [federer_4_2_2_pushforward_boundary]: if m > 0 then
    f_{#u}(dT) = d(f_{#u}T), where dT is u admissible, Federer 4.2.2,
    pp. 397-398. *)
Theorem federer_4_2_2_pushforward_boundary (u : X -> R)
    (hu : is_admissible_weight u) (f : X -> Y)
    (hf : is_admissible_function u f) j (T : C j.+1)
    (hT : is_admissible_current u T) :
  @current_boundary R h2 k j FullY hFullY (admissible_pushforward hu hf hT) =
    admissible_pushforward hu hf (admissible_boundary_current hT).
Proof.
rewrite (@admissible_pushforward_boundary R h2 n k j u hu f hf T
  (admissible_current_degree hT) hT.2 hT).
rewrite /admissible_pushforward.
by rewrite (Prop_irrelevance hT.2
  (admissible_current_degree (admissible_boundary_current hT))).
Qed.

(** Source for [federer_4_2_2_deformation_chain_independent]: "If f, g,
    T are both u and v admissible, then ... H_u(f,g)T = H_v(f,g)T",
    Federer 4.2.2, p. 398. *)
Theorem federer_4_2_2_deformation_chain_independent (u v : X -> R)
    (hu : is_admissible_weight u) (hv : is_admissible_weight v) (f g : X -> Y)
    (hfu : is_admissible_function u f) (hfv : is_admissible_function v f)
    (hgu : is_admissible_function u g) (hgv : is_admissible_function v g)
    m (T : C m) (hTu : is_admissible_current u T)
    (hTv : is_admissible_current v T) :
  admissible_deformation_chain hu hfu hgu hTu =
    admissible_deformation_chain hv hfv hgv hTv.
Proof. exact: admissible_deformation_chain_independent. Qed.

(** Source for [federer_4_2_2_homotopy_formula]: if m > 0 then
    g_{#u}T - f_{#u}T = d[H_u(f,g)T] + H_u(f,g)(dT), Federer 4.2.2,
    pp. 397-398. *)
Theorem federer_4_2_2_homotopy_formula (u : X -> R)
    (hu : is_admissible_weight u) (f g : X -> Y)
    (hf : is_admissible_function u f) (hg : is_admissible_function u g)
    j (T : C j.+1) (hT : is_admissible_current u T) :
  admissible_pushforward hu hg hT - admissible_pushforward hu hf hT =
    @current_boundary R h2 k j.+1 FullY hFullY
      (admissible_deformation_chain hu hf hg hT) +
    admissible_deformation_chain hu hf hg (admissible_boundary_current hT).
Proof. exact: admissible_homotopy_formula. Qed.

(** Source for [federer_4_2_2_homotopy_formula_zero]: if m = 0 then
    g_{#u}T - f_{#u}T = d[H_u(f,g)T], Federer 4.2.2, p. 398. *)
Theorem federer_4_2_2_homotopy_formula_zero (u : X -> R)
    (hu : is_admissible_weight u) (f g : X -> Y)
    (hf : is_admissible_function u f) (hg : is_admissible_function u g)
    (T : C 0%N) (hT : is_admissible_current u T) :
  admissible_pushforward hu hg hT - admissible_pushforward hu hf hT =
    @current_boundary R h2 k 0%N FullY hFullY
      (admissible_deformation_chain hu hf hg hT).
Proof. exact: admissible_homotopy_formula_zero. Qed.

(** Source for [federer_4_2_2_normal]: "f_{#u}T is in N_m(R^k) and
    H_u(f,g)T is in N_{m+1}(R^k)", Federer 4.2.2, p. 398. *)
Theorem federer_4_2_2_normal (u : X -> R) (hu : is_admissible_weight u)
    (f g : X -> Y) (hf : is_admissible_function u f)
    (hg : is_admissible_function u g) m (T : C m)
    (hT : is_admissible_current u T) :
  @is_normal_current R h2 k FullY hFullY m (admissible_pushforward hu hf hT) /\
  @is_normal_current R h2 k FullY hFullY (1 + m)%N
    (admissible_deformation_chain hu hf hg hT).
Proof.
split; first exact: admissible_pushforward_normal.
exact: admissible_deformation_chain_normal.
Qed.

(** Source for [federer_4_2_2_pushforward_rectifiable]: "If T is
    rectifiable, so is f_{#u}T", Federer 4.2.2, p. 398. *)
Theorem federer_4_2_2_pushforward_rectifiable (u : X -> R)
    (hu : is_admissible_weight u) (f : X -> Y)
    (hf : is_admissible_function u f) m (T : C m)
    (hT : is_admissible_current u T) :
  @is_rectifiable_current R h2 n Full hFull m T ->
  @is_rectifiable_current R h2 k FullY hFullY m
    (admissible_pushforward hu hf hT).
Proof. exact: admissible_pushforward_rectifiable. Qed.

(** Source for [federer_4_2_2_deformation_chain_rectifiable]: "If T is
    rectifiable, so are f_{#u}T and H_u(f,g)T", Federer 4.2.2, p. 398,
    the part concerning H_u(f,g)T. *)
Theorem federer_4_2_2_deformation_chain_rectifiable (u : X -> R)
    (hu : is_admissible_weight u) (f g : X -> Y)
    (hf : is_admissible_function u f) (hg : is_admissible_function u g)
    m (T : C m) (hT : is_admissible_current u T) :
  @is_rectifiable_current R h2 n Full hFull m T ->
  @is_rectifiable_current R h2 k FullY hFullY (1 + m)%N
    (admissible_deformation_chain hu hf hg hT).
Proof. exact: admissible_deformation_chain_rectifiable. Qed.
End AdmissibleDeformationEndpoints.
