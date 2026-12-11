(** Allard (1972), 4.2, printed pp. 434–435, for M = U = R^n; blueprint
    al:4.2 and al:4.2:lem. The first variation of a varifold V is the
    functional δV(g) = ∫ Dg(x) • S dV(x, S) on the smooth vector fields g
    with compact support ([first_variation]); the integrand belongs to
    K(G_k(R^n)), so that the integral is a real number
    ([first_variation_integrand_K]). The total variation ‖δV‖
    ([total_first_variation]) is the largest Borel regular measure over R^n
    with ‖δV‖(G) = sup {δV(g) : spt g ⊆ G, |g| ≤ 1} for open G
    ([total_first_variation_open], [total_first_variation_is_measure],
    [total_first_variation_borel_regular], [total_first_variation_largest]).
    The countable subadditivity on open sets uses the smooth partitions of
    unity of Federer 3.1.13, and the measure is obtained from the open set
    content as in Federer 2.5.14. The module also contains the calculus of
    test fields needed for these proofs and the stationarity conditions. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology
  normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric FiniteCoordinates Hom HomInner Bilinear InnerProductUP
  TensorUP NormDifferentialUP NormClassOneUP NormRegularity NormMetric
  HilbertFormCompactness MeasureUP MetricSubsetBackground
  CompactSupportFunctionUP HomInnerCoordinates EuclideanClosedSupportTubeNorm
  EuclideanCellBoxApproximation SmoothCompactSet NormClassOneDirectionalField
  NormRegularityOperations NormRegularityBilinear NormClassOneActualField
  NormDifferentialArithmetic NormDifferentialScalarProduct
  NormDifferentialDirectional NormDifferentialLinear NormOpenDomainLaws
  RealNormUP InnerNormTopologyAdapters FiniteNormSmoothPartitionExistence
  SmoothCompactPartitionUP SmoothPartitionCompactSelection NonnegativeSum
  OpenCoverContentUP OpenCoverContentLaws OpenCoverEnvelope
  MeasurableSeparationUP CaratheodoryMetricCriterion BorelRegularMeasureUP
  TopologicalBorel MetricClosedBalls MeasureScaleIntegral
  CompactSupportUniformBound.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors
  AllardHomInnerProduct AllardVarifolds AllardImageVarifoldMaps
  AllardProjectionContinuity AllardWeakTopology AllardCountableDense
  AllardFirstVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Functional.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation NX := (inner_norm hBn).
Local Notation hNX := (inner_norm_real_norm hBn).
Local Notation RM := (real_norm_metric_space hNX).
Local Notation RnM := (inner_metric_space hBn).
Local Notation HEn := (inner_metric_space (hom_inner_productP hBn hBn hbn)).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation KB := (@compactly_supported_continuous_functions R GB).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation dvi := (@simplified_first_variation_integrand R n k).
Local Notation spt g := (closure [set y : RnM | g y <> (0 : Rn)]).

(** Source for [test_field_support_compact]: Allard 2.5, p. 423: the
    support of a test field is compact, here in the topology of the inner
    metric of R^n. Supporting lemma. *)
Lemma test_field_support_compact (g : Rn -> Rn) (Dg : Rn -> Hom Rn Rn) :
  is_first_variation_test_field setT g Dg -> compact (spt g).
Proof.
move=> hg; have hc := first_variation_test_compact hg.
apply/(inner_norm_compact_topology_iff hBn).
rewrite -(@euclidean_inner_norm_closure R n).
have e : [set x : RM | first_variation_support setT g x] =
    @closure RM [set y : RM | g y <> (0 : Rn)].
  by apply/seteqP; split=> x; [case|split].
by rewrite e in hc.
Qed.

(** Source for [test_field_differential_support]: Federer 4.1.1, p. 346:
    Dg vanishes off the support of g. Supporting lemma. *)
Lemma test_field_differential_support (g : Rn -> Rn) (Dg : Rn -> Hom Rn Rn) :
  is_first_variation_test_field setT g Dg ->
  forall x, ~ spt g x -> Dg x = 0.
Proof.
move=> hg x hx.
have hc := first_variation_test_compact hg.
pose C : set Rn := @closure RM [set y : RM | g y <> (0 : Rn)].
have e : [set x : RM | first_variation_support setT g x] = C.
  by apply/seteqP; split=> y; [case|split].
rewrite e in hc.
pose K := @Build_smooth_compact_set R Rn NX hNX (fun _ => True) C
  (fun _ _ => I) hc.
have hzero y : ~ smooth_compact_carrier K y -> g y = 0.
  by move=> hy; apply: contrapT=> hn; apply: hy; exact: subset_closure.
have hD y : has_norm_differential NX NX (fun _ => True) g y (Dg y).
  exact: (norm_class_one_differential (first_variation_test_differential hg) I).
apply: (@norm_differential_zero_off_compact R Rn Rn NX NX hNX hNX K g Dg
  hzero hD).
by rewrite /= /C (@euclidean_inner_norm_closure R n).
Qed.

Local Notation ident := (hom_of_linear (linear_id Rn)).

(** Source for [first_variation_integrand_trace]: Allard 2.3(5), p. 422:
    Dg(x) • S = trace(Dg(x) ∘ S) = (Dg(x) ∘ S) • 1 for S ∈ G(n, k).
    Supporting lemma. *)
Lemma first_variation_integrand_trace (Dg : Rn -> Hom Rn Rn) (z : GB) :
  dvi Dg z = hom_inner hBn hBn hbn
    (hom_comp (Dg z.1) (set_val z.2 : Hom Rn Rn)) ident.
Proof.
rewrite /simplified_first_variation_integrand.
rewrite (allard_2_3_5 (projection_grassmannP z.2) (Dg z.1)).2.
have [e [he ho]] := orthonormal_basis_exists_finite hBn hbn.
rewrite (trace_orthonormal hBn hbn he ho).
rewrite (hom_inner_orthonormal_sum hBn hBn hbn he ho).
by apply: eq_bigr=> i _; rewrite hom_of_linearE.
Qed.

(** Source for [first_variation_integrand_K]: Allard 4.2, p. 434: for a
    test field g, [(x, S) ↦ Dg(x) • S] is continuous with compact support on
    G_k(R^n), since G(n, k) is compact. Supporting lemma. *)
Lemma first_variation_integrand_K (g : Rn -> Rn) (Dg : Rn -> Hom Rn Rn) :
  is_first_variation_test_field setT g Dg -> KB (dvi Dg).
Proof.
move=> hg; have hF := first_variation_test_differential hg.
have h1 : continuous (fun z : GB => (Dg z.1 : HEn)).
  exact: (continuous_function_composition
    (@grassmann_bundle_point_continuous R n k)
    (class_one_differential_continuous hF)).
have h2 : continuous (fun z : GB => (set_val z.2 : HEn)).
  apply: (continuous_function_composition
    (@grassmann_bundle_plane_continuous R n k)).
  exact: metric_subset_inclusion_continuous.
have h3 := hom_comp_continuous_param h1 h2.
split.
- have e : dvi Dg = (fun z : GB => hom_inner hBn hBn hbn
      (hom_comp (Dg z.1) (set_val z.2 : Hom Rn Rn)) ident).
    by apply: funext=> z; exact: first_variation_integrand_trace.
  rewrite e=> z.
  exact: (continuous_comp (h3 z) (@hom_inner_continuous R n ident _)).
- apply: (real_function_compact_support_in_closed_set (K := pi @^-1` (spt g))).
  + exact: (@grassmann_bundle_point_proper R n k) _
      (test_field_support_compact hg).
  + apply: (@preimage_closed _ _ pi (spt g)); last exact: closed_closure.
    by move=> z _; exact: (@grassmann_bundle_point_continuous R n k).
  + move=> z hz; rewrite /simplified_first_variation_integrand.
    rewrite (test_field_differential_support hg hz).
    exact: (bil0l (inner_bilinear (hom_inner_productP hBn hBn hbn))).
Qed.

(** Source for [first_variation]: Allard 4.2(1), pp. 434–435, with the
    Euclidean formula of blueprint al:4.2:lem:
    δV(g) = ∫ Dg(x) • S dV(x, S). The value is that of [radon_value]; it
    depends on g only through its differential Dg. Definition. *)
Definition first_variation (V : set GB -> \bar R) (Dg : Rn -> Hom Rn Rn) : R :=
  radon_value V (dvi Dg).

(** Source for [first_variation_integral]: Allard 4.2(1), p. 434: for a
    varifold V and a test field g, the integral defining δV(g) exists and
    equals the real number [first_variation V Dg]. Direct formalisation. *)
Lemma first_variation_integral (V : set GB -> \bar R) (g : Rn -> Rn)
    (Dg : Rn -> Hom Rn Rn) :
  is_varifold V -> is_first_variation_test_field setT g Dg ->
  has_simplified_first_variation_value V Dg (first_variation V Dg)%:E.
Proof.
move=> [hm hr] hg.
exact: (radon_value_integral hm hr (first_variation_integrand_K hg)).
Qed.

(** Source for [test_field_differential]: Dg(x) is the differential of g
    at every point x. Supporting lemma. *)
Lemma test_field_differential (g : Rn -> Rn) (Dg : Rn -> Hom Rn Rn) :
  is_first_variation_test_field setT g Dg ->
  forall x, has_norm_differential NX NX setT g x (Dg x).
Proof.
by move=> hg x; exact: (norm_class_one_differential
  (first_variation_test_differential hg) I).
Qed.

(** Source for [test_field_zero_off_support]: g vanishes off its support.
    Supporting lemma. *)
Lemma test_field_zero_off_support (g : Rn -> Rn) (x : Rn) :
  ~ spt g x -> g x = 0.
Proof.
by move=> hx; apply: contrapT=> hn; apply: hx; exact: subset_closure.
Qed.

(** Source for [test_field_intro]: a smooth map g with differential Dg
    which vanishes off a compact set is a test field. Supporting lemma. *)
Lemma test_field_intro (g : Rn -> Rn) (Dg : Rn -> Hom Rn Rn) (K : set Rn) :
  norm_class_all_orders hNX hNX setT g ->
  (forall x, has_norm_differential NX NX setT g x (Dg x)) ->
  compact (K : set RnM) -> (forall x, ~ K x -> g x = 0) ->
  is_first_variation_test_field setT g Dg.
Proof.
move=> hs hD hK hz; split.
- exact: openT.
- exact: hs.
- apply: (norm_class_one_actual_field hNX hNX
    ((norm_class_firstP hNX hNX setT g).1 (hs 1%N)))=> x _.
  exact: hD.
- have hKr : compact (K : set RM) :=
    (inner_norm_compact_topology_iff hBn K).1 hK.
  have hcl : closed (K : set RM) :=
    compact_closed (@metric_hausdorff R RM) hKr.
  have e : [set x : RM | first_variation_support setT g x] =
      @closure RM [set y : RM | g y <> (0 : Rn)].
    by apply/seteqP; split=> y; [case|split].
  rewrite e; apply: (subclosed_compact (@closed_closure RM _) hKr).
  rewrite [X in _ `<=` X]((closure_id (K : set RM)).1 hcl).
  apply: closureS=> y hy; apply: contrapT=> hn; exact: hy (hz y hn).
Qed.

(** Source for [test_field_zero]: the zero field is a test field.
    Supporting lemma. *)
Lemma test_field_zero :
  is_first_variation_test_field setT (fun _ : Rn => (0 : Rn))
    (fun _ : Rn => (0 : Hom Rn Rn)).
Proof.
have hint (x : Rn) : norm_domain_interior NX setT x :=
  @norm_full_domain_interior R Rn NX x.
apply: (test_field_intro (K := set0)).
- move=> j; exact: (@norm_class_constant R Rn Rn NX NX hNX hNX setT 0 j
    (fun x _ => hint x)).
- move=> x; exact: (@norm_differential_constant R Rn Rn NX NX hNX hNX setT x
    0 (hint x)).
- exact: compact0.
- by [].
Qed.

(** Source for [test_field_add]: Allard 4.2, p. 434: X(R^n) is closed
    under addition, with D(g + g') = Dg + Dg'. Supporting lemma. *)
Lemma test_field_add (g g' : Rn -> Rn) (Dg Dg' : Rn -> Hom Rn Rn) :
  is_first_variation_test_field setT g Dg ->
  is_first_variation_test_field setT g' Dg' ->
  is_first_variation_test_field setT (fun x => g x + g' x)
    (fun x => Dg x + Dg' x).
Proof.
move=> hg hg'; apply: (test_field_intro (K := spt g `|` spt g')).
- move=> j; exact: (@norm_class_add R Rn Rn NX NX hNX hNX setT g g' j
    (first_variation_test_smooth hg j) (first_variation_test_smooth hg' j)).
- move=> x; exact: (@norm_differential_add R Rn Rn NX NX hNX setT g g' x
    (Dg x) (Dg' x) (test_field_differential hg x)
    (test_field_differential hg' x)).
- exact: compactU (test_field_support_compact hg)
    (test_field_support_compact hg').
- move=> x hx.
  have h1 : ~ spt g x by move=> h; apply: hx; left.
  have h2 : ~ spt g' x by move=> h; apply: hx; right.
  by rewrite (test_field_zero_off_support h1)
    (test_field_zero_off_support h2) addr0.
Qed.

(** Source for [test_field_scale]: Allard 4.2, p. 434: X(R^n) is closed
    under multiplication by real numbers, with D(c g) = c Dg. Supporting
    lemma. *)
Lemma test_field_scale (c : R) (g : Rn -> Rn) (Dg : Rn -> Hom Rn Rn) :
  is_first_variation_test_field setT g Dg ->
  is_first_variation_test_field setT (fun x => c *: g x)
    (fun x => c *: Dg x).
Proof.
move=> hg; apply: (test_field_intro (K := spt g)).
- move=> j; exact: (@norm_class_scale R Rn Rn NX NX hNX hNX setT g c j
    (first_variation_test_smooth hg j)).
- move=> x; exact: (@norm_differential_scale R Rn Rn NX NX hNX hNX setT g x
    (Dg x) c (test_field_differential hg x)).
- exact: test_field_support_compact hg.
- by move=> x hx; rewrite (test_field_zero_off_support hx) scaler0.
Qed.

(** Source for [test_field_product]: Federer 3.1.11, pp. 220–222: the product
    χ g of a smooth real valued function χ and a test field g is a test
    field, with D(χ g)(x) = Dχ(x) · g(x) + χ(x) Dg(x). Supporting lemma. *)
Lemma test_field_product (chi : Rn -> R) (Dchi : Rn -> Hom Rn R^o)
    (g : Rn -> Rn) (Dg : Rn -> Hom Rn Rn) :
  norm_class_all_orders hNX (scalar_absolute_value_norm R) setT chi ->
  (forall x, has_norm_differential NX (fun t : R^o => `|t|) setT chi x
    (Dchi x)) ->
  is_first_variation_test_field setT g Dg ->
  is_first_variation_test_field setT (fun x => chi x *: g x)
    (fun x => scalar_vector_product_linear_term (chi x) (g x) (Dchi x)
      (Dg x)).
Proof.
move=> hchi hDchi hg; apply: (test_field_intro (K := spt g)).
- move=> j; exact: (@norm_class_scalar_product R Rn Rn NX NX hNX hNX setT
    chi g j (hchi j) (first_variation_test_smooth hg j)).
- move=> x; exact: (@norm_differential_scalar_product R Rn Rn NX NX hNX hNX
    setT chi g x (Dchi x) (Dg x) (hDchi x) (test_field_differential hg x)).
- exact: test_field_support_compact hg.
- by move=> x hx; rewrite (test_field_zero_off_support hx) scaler0.
Qed.

(** Source for [test_field_differential_unique]: the differential of a
    test field is unique. Supporting lemma. *)
Lemma test_field_differential_unique (g : Rn -> Rn)
    (Dg Dg' : Rn -> Hom Rn Rn) :
  is_first_variation_test_field setT g Dg ->
  is_first_variation_test_field setT g Dg' -> Dg = Dg'.
Proof.
move=> hg hg'; apply: funext=> x.
exact: (@norm_differential_unique R Rn Rn NX NX hNX hNX setT g x (Dg x)
  (Dg' x) (test_field_differential hg x) (test_field_differential hg' x)).
Qed.

(** Source for [first_variation_add]: Allard 4.2, p. 434: δV is additive
    on X(R^n). Direct formalisation. *)
Lemma first_variation_add (V : set GB -> \bar R) (g g' : Rn -> Rn)
    (Dg Dg' : Rn -> Hom Rn Rn) :
  is_varifold V -> is_first_variation_test_field setT g Dg ->
  is_first_variation_test_field setT g' Dg' ->
  first_variation V (fun x => Dg x + Dg' x) =
    first_variation V Dg + first_variation V Dg'.
Proof.
move=> [hm hr] hg hg'; rewrite /first_variation.
have -> : dvi (fun x => Dg x + Dg' x) = (fun z => dvi Dg z + dvi Dg' z).
  apply: funext=> z; rewrite /simplified_first_variation_integrand.
  exact: (bilDl (inner_bilinear (hom_inner_productP hBn hBn hbn))).
exact: radon_value_add hm hr (first_variation_integrand_K hg)
  (first_variation_integrand_K hg').
Qed.

(** Source for [first_variation_scale]: Allard 4.2, p. 434: δV is
    homogeneous on X(R^n). Direct formalisation. *)
Lemma first_variation_scale (V : set GB -> \bar R) (c : R) (g : Rn -> Rn)
    (Dg : Rn -> Hom Rn Rn) :
  is_varifold V -> is_first_variation_test_field setT g Dg ->
  first_variation V (fun x => c *: Dg x) = c * first_variation V Dg.
Proof.
move=> [hm hr] hg; rewrite /first_variation.
have -> : dvi (fun x => c *: Dg x) = (fun z => c * dvi Dg z).
  apply: funext=> z; rewrite /simplified_first_variation_integrand.
  exact: (bilZl (inner_bilinear (hom_inner_productP hBn hBn hbn))).
exact: radon_value_scale hm hr (first_variation_integrand_K hg).
Qed.

(** Source for [first_variation_admissible]: Allard 4.2, p. 435: the test
    fields g with spt g ⊆ G and |g| ≤ 1. Definition. *)
Definition first_variation_admissible (G : set RnM) (g : Rn -> Rn)
    (Dg : Rn -> Hom Rn Rn) : Prop :=
  [/\ is_first_variation_test_field setT g Dg, spt g `<=` G &
    forall x, NX (g x) <= 1].

(** Source for [first_variation_open_mass]: Allard 4.2, p. 435:
    sup {δV(g) : g ∈ X(R^n), spt g ⊆ G and |g| ≤ 1}, the value of ‖δV‖ on
    an open set G. Definition. *)
Definition first_variation_open_mass (V : set GB -> \bar R) (G : set RnM) :
    \bar R :=
  ereal_sup [set a | exists g Dg, first_variation_admissible G g Dg /\
    a = (first_variation V Dg)%:E].

(** Source for [total_first_variation]: Allard 4.2, p. 435, and blueprint
    al:4.2: the total variation ‖δV‖,
    ‖δV‖(A) = inf {‖δV‖(G) : A ⊆ G, G open}. Definition. *)
Definition total_first_variation (V : set GB -> \bar R) (A : set RnM) :
    \bar R :=
  ereal_inf [set a | exists G : set RnM,
    [/\ open G, A `<=` G & a = first_variation_open_mass V G]].

(** Source for [first_variation_zero]: δV(0) = 0. Supporting lemma. *)
Lemma first_variation_zero (V : set GB -> \bar R) :
  is_varifold V -> first_variation V (fun _ : Rn => (0 : Hom Rn Rn)) = 0.
Proof.
move=> [hm hr]; rewrite /first_variation.
have -> : dvi (fun _ : Rn => (0 : Hom Rn Rn)) = (fun _ : GB => 0).
  apply: funext=> z; rewrite /simplified_first_variation_integrand.
  exact: (bil0l (inner_bilinear (hom_inner_productP hBn hBn hbn))).
exact: radon_value_zero hm hr.
Qed.

(** Source for [first_variation_admissible_zero]: the zero field is
    admissible for every G. Supporting lemma. *)
Lemma first_variation_admissible_zero (G : set RnM) :
  first_variation_admissible G (fun _ : Rn => (0 : Rn))
    (fun _ : Rn => (0 : Hom Rn Rn)).
Proof.
split; first exact: test_field_zero.
- have -> : [set y : RnM | (0 : Rn) <> 0] = set0.
    by apply/seteqP; split=> y.
  by rewrite closure0.
- by move=> x; rewrite (inner_norm0 hBn) ler01.
Qed.

(** Source for [first_variation_open_mass_ge0]: the supremum defining
    ‖δV‖(G) is nonnegative. Supporting lemma. *)
Lemma first_variation_open_mass_ge0 (V : set GB -> \bar R) (G : set RnM) :
  is_varifold V -> (0 <= first_variation_open_mass V G)%E.
Proof.
move=> hV; apply: ereal_sup_ubound.
exists (fun _ : Rn => (0 : Rn)), (fun _ : Rn => (0 : Hom Rn Rn)); split.
- exact: first_variation_admissible_zero.
- by rewrite (first_variation_zero hV).
Qed.

(** Source for [first_variation_open_mass_mono]: blueprint al:4.2:lem:
    the supremum is monotone in G. Supporting lemma. *)
Lemma first_variation_open_mass_mono (V : set GB -> \bar R) (G G' : set RnM) :
  G `<=` G' ->
  (first_variation_open_mass V G <= first_variation_open_mass V G')%E.
Proof.
move=> hGG; apply: ereal_sup_le=> a [g [Dg [[hg hs hb] ha]]].
by exists g, Dg; split=> //; split=> // x hx; exact: hGG (hs x hx).
Qed.

(** Source for [total_first_variation_open]: Allard 4.2, p. 435, and
    blueprint al:4.2:lem: ‖δV‖(G) = sup {δV(g) : spt g ⊆ G, |g| ≤ 1} for
    open G. Direct formalisation. *)
Lemma total_first_variation_open (V : set GB -> \bar R) (G : set RnM) :
  open G -> total_first_variation V G = first_variation_open_mass V G.
Proof.
move=> hG; apply/eqP; rewrite eq_le; apply/andP; split.
- by apply: ereal_inf_lbound; exists G; split.
- apply: le_ereal_inf_tmp=> a [G' [hG' hGG ->]].
  exact: first_variation_open_mass_mono.
Qed.

(** Source for [total_first_variation_mono]: ‖δV‖ is monotone.
    Supporting lemma. *)
Lemma total_first_variation_mono (V : set GB -> \bar R) (A A' : set RnM) :
  A `<=` A' -> (total_first_variation V A <= total_first_variation V A')%E.
Proof.
move=> hAA; apply: le_ereal_inf_tmp=> a [G [hG hAG ->]].
by apply: ereal_inf_lbound; exists G; split=> // x hx; exact: hAG (hAA x hx).
Qed.

(** Source for [total_first_variation_ge0]: ‖δV‖ is nonnegative.
    Supporting lemma. *)
Lemma total_first_variation_ge0 (V : set GB -> \bar R) (A : set RnM) :
  is_varifold V -> (0 <= total_first_variation V A)%E.
Proof.
move=> hV; apply: le_ereal_inf_tmp=> a [G [_ _ ->]].
exact: first_variation_open_mass_ge0.
Qed.

(** Source for [test_field_sum]: a finite sum of test fields is a test
    field, with the sum of the differentials. Supporting lemma. *)
Lemma test_field_sum (J : Type) (r : seq J) (g_ : J -> Rn -> Rn)
    (Dg_ : J -> Rn -> Hom Rn Rn) :
  (forall j, is_first_variation_test_field setT (g_ j) (Dg_ j)) ->
  is_first_variation_test_field setT (fun x => \sum_(j <- r) g_ j x)
    (fun x => \sum_(j <- r) Dg_ j x).
Proof.
move=> h; elim: r=> [|j r ih].
- have -> : (fun x : Rn => \sum_(j <- [::]) g_ j x) = (fun _ => 0).
    by apply: funext=> x; rewrite big_nil.
  have -> : (fun x : Rn => \sum_(j <- [::]) Dg_ j x) = (fun _ => 0).
    by apply: funext=> x; rewrite big_nil.
  exact: test_field_zero.
- have -> : (fun x : Rn => \sum_(i <- j :: r) g_ i x) =
      (fun x => g_ j x + \sum_(i <- r) g_ i x).
    by apply: funext=> x; rewrite big_cons.
  have -> : (fun x : Rn => \sum_(i <- j :: r) Dg_ i x) =
      (fun x => Dg_ j x + \sum_(i <- r) Dg_ i x).
    by apply: funext=> x; rewrite big_cons.
  exact: test_field_add (h j) ih.
Qed.

(** Source for [first_variation_sum]: δV is additive on finite sums of
    test fields. Supporting lemma. *)
Lemma first_variation_sum (V : set GB -> \bar R) (J : Type) (r : seq J)
    (g_ : J -> Rn -> Rn) (Dg_ : J -> Rn -> Hom Rn Rn) :
  is_varifold V ->
  (forall j, is_first_variation_test_field setT (g_ j) (Dg_ j)) ->
  first_variation V (fun x => \sum_(j <- r) Dg_ j x) =
    \sum_(j <- r) first_variation V (Dg_ j).
Proof.
move=> hV h; elim: r=> [|j r ih].
- have -> : (fun x : Rn => \sum_(j <- [::]) Dg_ j x) = (fun _ => 0).
    by apply: funext=> x; rewrite big_nil.
  by rewrite big_nil; exact: first_variation_zero.
- have -> : (fun x : Rn => \sum_(i <- j :: r) Dg_ i x) =
      (fun x => Dg_ j x + \sum_(i <- r) Dg_ i x).
    by apply: funext=> x; rewrite big_cons.
  rewrite big_cons -ih.
  exact: first_variation_add hV (h j) (test_field_sum r h).
Qed.

Local Notation hNS := (scalar_absolute_value_norm R).

(** Source for [smooth_scalar_sum]: a finite sum of smooth real valued
    functions is smooth. Supporting lemma. *)
Lemma smooth_scalar_sum (J : eqType) (r : seq J) (P : pred J)
    (v : J -> Rn -> R) :
  (forall s, s \in r -> norm_class_all_orders hNX hNS setT (v s)) ->
  norm_class_all_orders hNX hNS setT (fun x => \sum_(s <- r | P s) v s x).
Proof.
move=> hv j.
have hint (x : Rn) : norm_domain_interior NX setT x :=
  @norm_full_domain_interior R Rn NX x.
have h0 : norm_class hNX hNS setT (fun _ : Rn => (0 : R^o)) j.
  exact: (@norm_class_constant R Rn R^o NX _ hNX hNS setT 0 j
    (fun x _ => hint x)).
elim: r hv=> [|s r ih] hv.
- have -> : (fun x : Rn => \sum_(s <- [::] | P s) v s x) = (fun _ => 0).
    by apply: funext=> x; rewrite big_nil.
  exact: h0.
- have -> : (fun x : Rn => \sum_(i <- s :: r | P i) v i x) =
      (fun x => (if P s then v s x else 0) + \sum_(i <- r | P i) v i x).
    by apply: funext=> x; rewrite big_cons; case: (P s); rewrite ?add0r.
  apply: (@norm_class_add R Rn R^o NX _ hNX hNS setT
    (fun x => if P s then v s x else 0)
    (fun x => \sum_(i <- r | P i) v i x) j).
  + case: (P s); last exact: h0.
    exact: (hv s (mem_head s r) j).
  + by apply: ih=> i hi; apply: hv; rewrite inE hi orbT.
Qed.

(** Source for [smooth_scalar_differential]: a smooth real valued
    function has a differential at every point. Supporting lemma. *)
Lemma smooth_scalar_differential (chi : Rn -> R) :
  norm_class_all_orders hNX hNS setT chi ->
  exists Dchi : Rn -> Hom Rn R^o, forall x,
    has_norm_differential NX (fun t : R^o => `|t|) setT chi x (Dchi x).
Proof.
move=> h.
have [D hD] := (norm_class_firstP hNX hNS setT chi).1 (h 1%N).
by exists D=> x; exact: (norm_class_one_differential hD I).
Qed.

(** Source for [scalar_sum_support]: the support of a finite sum of
    functions with supports in A lies in A. Supporting lemma. *)
Lemma scalar_sum_support (J : eqType) (r : seq J) (P : pred J)
    (v : J -> Rn -> R) (A : set RnM) :
  (forall s, s \in r -> P s ->
    closure [set x : RnM | v s x <> 0] `<=` A) ->
  closure [set x : RnM | \sum_(s <- r | P s) v s x <> 0] `<=` A.
Proof.
elim: r=> [|s r ih] hv.
- have -> : [set x : RnM | \sum_(s <- [::] | P s) v s x <> 0] = set0.
    by apply/seteqP; split=> x //=; rewrite big_nil.
  by rewrite closure0.
- have hsub : [set x : RnM | \sum_(i <- s :: r | P i) v i x <> 0] `<=`
      [set x : RnM | P s /\ v s x <> 0] `|`
      [set x : RnM | \sum_(i <- r | P i) v i x <> 0].
    move=> x /=; rewrite big_cons; case hP: (P s)=> hx.
    + case: (pselect (v s x = 0))=> [h0|hn]; last by left.
      by right; move: hx; rewrite h0 add0r.
    + by right.
  apply: subset_trans (closureS hsub) _; rewrite closureU.
  move=> x [hx|hx].
  + case hP: (P s).
    * apply: (hv s (mem_head s r) hP).
      by apply: closureS hx=> y [].
    * have e : [set x : RnM | false /\ v s x <> 0] = set0.
        by apply/seteqP; split=> y // [].
      by move: hx; rewrite hP e closure0.
  + by apply: ih hx=> i hi; apply: hv; rewrite inE hi orbT.
Qed.

(** Source for [first_variation_open_mass_cover]: blueprint al:4.2:lem:
    if the open sets of C cover W, then
    sup {δV(g) : spt g ⊆ W, |g| ≤ 1} ≤ Σ_{U ∈ C} sup {δV(g) : spt g ⊆ U,
    |g| ≤ 1}. A partition of unity subordinate to C (Federer 3.1.13,
    p. 224) has only finitely many members not vanishing on spt g; grouping
    them by a member of C containing their supports writes g as a finite
    sum of fields χ_U g admissible for members U of C. Direct
    formalisation. *)
Lemma first_variation_open_mass_cover (V : set GB -> \bar R) (W : set RnM)
    (C : set (set RnM)) :
  is_varifold V -> (forall U, C U -> open U) -> W `<=` \bigcup_(U in C) U ->
  (first_variation_open_mass V W <=
    nonnegative_sum C (first_variation_open_mass V))%E.
Proof.
move=> hV hC hWC; apply: ge_ereal_sup=> _ [g [Dg [[hg hs hb] ->]]].
pose Phi : set (set RM) := C.
have hPhi (A : set RM) : Phi A -> open A.
  by move=> hA; apply/(inner_norm_openP hBn A); exact: hC.
have [J [I [v [hIc [hv hsup]]]]] :=
  @finite_norm_smooth_partition_exists R Rn NX hNX n _ hbn Phi hPhi.
pose U : set Rn := \bigcup_(A in Phi) A.
pose K : set Rn := spt g.
have hKU : K `<=` U by move=> x hx; exact: hWC (hs x hx).
have hKc : compact (K : set RM) :=
  (inner_norm_compact_topology_iff hBn K).1 (test_field_support_compact hg).
pose KK := @Build_smooth_compact_set R Rn NX hNX U K hKU hKc.
have [F [hFI hF0]] := smooth_partition_compact_active_selection hv KK.
have hch s : exists A : set Rn, I s ->
    Phi A /\ @real_function_support R RM (v s) `<=` A.
  case: (pselect (I s))=> [hI|hn]; last by exists set0.
  by have [A hA] := hsup s hI; exists A.
have [a ha] := choice hch.
pose T : {fset (set Rn)} := [fset a s | s in F]%fset.
pose chi (A : set Rn) (x : Rn) : R := \sum_(s <- F | a s == A) v s x.
have hvs s : s \in F -> norm_class_all_orders hNX hNS setT (v s).
  by move=> hsF; exact: (smooth_partition_global_class hv (hFI s hsF)).
have hchis A : norm_class_all_orders hNX hNS setT (chi A) :=
  smooth_scalar_sum (fun s => a s == A) hvs.
have hDchi A := smooth_scalar_differential (hchis A).
have [Dchi hDchiP] := choice hDchi.
pose gA (A : set Rn) (x : Rn) : Rn := chi A x *: g x.
pose DA (A : set Rn) (x : Rn) : Hom Rn Rn :=
  scalar_vector_product_linear_term (chi A x) (g x) (Dchi A x) (Dg x).
have hgA A : is_first_variation_test_field setT (gA A) (DA A) :=
  test_field_product (hchis A) (hDchiP A) hg.
have hrange s x : s \in F -> 0 <= v s x <= 1.
  by move=> hsF; exact: (smooth_partition_global_range hv (hFI s hsF) x).
have hone x : K x -> \sum_(s <- F) v s x = 1.
  move=> hx.
  have h := smooth_partition_sum_one hv (hKU x hx) hFI
    (fun s hI hn => hF0 x hx s hI hn).
  by rewrite -h.
have hsumchi x : \sum_(A <- T) chi A x = \sum_(s <- F) v s x.
  by rewrite /chi /T -partition_big_imfset.
have hgsum : g = (fun x => \sum_(A <- T) gA A x).
  apply: funext=> x; rewrite /gA -scaler_suml hsumchi.
  case: (pselect (K x))=> hx; first by rewrite (hone x hx) scale1r.
  by rewrite (test_field_zero_off_support hx) scaler0.
have hsumT := test_field_sum T hgA.
rewrite -hgsum in hsumT.
have hDg : Dg = (fun x => \sum_(A <- T) DA A x) :=
  test_field_differential_unique hg hsumT.
rewrite hDg (first_variation_sum T hV hgA).
have hterm A : A \in T -> ((first_variation V (DA A))%:E <=
    first_variation_open_mass V A)%E.
  move=> hAT; apply: ereal_sup_ubound; exists (gA A), (DA A); split=> //.
  split; first exact: hgA A.
  - have h1 : spt (gA A) `<=` closure [set x : RnM | chi A x <> 0].
      apply: closureS=> x /= hx hc; apply: hx.
      by rewrite /gA hc scale0r.
    apply: subset_trans h1 _; apply: scalar_sum_support=> s hsF /eqP has.
    rewrite -has -(@euclidean_inner_norm_closure R n).
    exact: (ha s (hFI s hsF)).2.
  - move=> x; rewrite /gA inner_normZ.
    case: (pselect (K x))=> hx; last first.
      by rewrite (test_field_zero_off_support hx) (inner_norm0 hBn) mulr0 ler01.
    have h0 : 0 <= chi A x.
      rewrite /chi big_seq_cond; apply: sumr_ge0=> s /andP [hsF _].
      by case/andP: (hrange s x hsF).
    have h1 : chi A x <= 1.
      rewrite -(hone x hx) /chi big_mkcond /= big_seq [X in _ <= X]big_seq.
      apply: ler_sum=> s hsF; case: (a s == A)=> //.
      by case/andP: (hrange s x hsF).
    rewrite (ger0_norm h0) -[X in _ <= X]mulr1.
    by apply: ler_pM=> //; exact: inner_norm_nonnegative.
rewrite -sumEFin.
apply: (@le_trans _ _ (\sum_(A <- T) first_variation_open_mass V A)%E).
  rewrite big_seq [X in (_ <= X)%E]big_seq.
  by apply: lee_sum=> A hA; exact: hterm.
apply: nonnegative_sum_upper=> A /imfsetP [s hsF ->].
exact: (ha s (hFI s hsF)).1.
Qed.

(** Source for [first_variation_open_mass_empty]: the supremum for the
    empty set is 0. Supporting lemma. *)
Lemma first_variation_open_mass_empty (V : set GB -> \bar R) :
  is_varifold V -> first_variation_open_mass V set0 = 0%E.
Proof.
move=> hV; apply/eqP; rewrite eq_le first_variation_open_mass_ge0 // andbT.
apply: ge_ereal_sup=> _ [g [Dg [[hg hs hb] ->]]].
have hD : Dg = (fun _ : Rn => (0 : Hom Rn Rn)).
  apply: funext=> x; apply: (test_field_differential_support hg).
  by move=> hx; exact: (hs x hx).
by rewrite hD (first_variation_zero hV).
Qed.

(** Source for [first_variation_open_mass_content]: blueprint
    al:4.2:lem with Federer 2.5.14, p. 107: the supremum is a content on
    the open sets with the countable cover property. Supporting lemma. *)
Lemma first_variation_open_mass_content (V : set GB -> \bar R) :
  is_varifold V ->
  is_open_cover_content (first_variation_open_mass V : set RnM -> \bar R).
Proof.
move=> hV; constructor.
- by move=> G _; exact: first_variation_open_mass_ge0.
- exact: first_variation_open_mass_empty.
- by move=> W C _ _ hC hWC; exact: first_variation_open_mass_cover.
Qed.

(** Source for [total_first_variation_envelope]: Federer 2.5.14, p. 107:
    ‖δV‖ is the infimum of the content over the open supersets. Supporting
    lemma. *)
Lemma total_first_variation_envelope (V : set GB -> \bar R) :
  is_open_cover_envelope (first_variation_open_mass V : set RnM -> \bar R)
    (total_first_variation V).
Proof.
constructor.
- by move=> S G hG hSG; apply: ereal_inf_lbound; exists G; split.
- move=> S b h; apply: le_ereal_inf_tmp=> _ [G [hG hSG ->]].
  exact: h G hG hSG.
Qed.

(** Source for [total_first_variation_is_measure]: Allard 4.2, p. 435,
    and blueprint al:4.2:lem: ‖δV‖ is a measure over R^n, by Federer
    2.5.14, p. 108. Direct formalisation. *)
Theorem total_first_variation_is_measure (V : set GB -> \bar R) :
  is_varifold V -> is_measure (total_first_variation V).
Proof.
move=> hV; have ha := first_variation_open_mass_content hV.
have e : total_first_variation V = open_cover_envelope ha.
  apply: funext=> S.
  exact: (open_cover_envelope_unique (total_first_variation_envelope V)
    (open_cover_envelope_specification ha) S).
by rewrite e; exact: open_cover_envelope_is_measure.
Qed.

(** Source for [first_variation_open_mass_disjoint]: blueprint
    al:4.2:lem: the supremum is superadditive on disjoint sets, because the
    sum of admissible fields for G_1 and G_2 is admissible for G_1 ∪ G_2.
    Supporting lemma. *)
Lemma first_variation_open_mass_disjoint (V : set GB -> \bar R)
    (G1 G2 : set RnM) :
  is_varifold V -> G1 `&` G2 = set0 ->
  (first_variation_open_mass V G1 + first_variation_open_mass V G2 <=
    first_variation_open_mass V (G1 `|` G2))%E.
Proof.
move=> hV hd.
set m := first_variation_open_mass V (G1 `|` G2).
have hm0 : (0 <= m)%E := first_variation_open_mass_ge0 _ hV.
have h1 : (first_variation_open_mass V G1 <= m)%E.
  by apply: first_variation_open_mass_mono=> x hx; left.
have h2 : (first_variation_open_mass V G2 <= m)%E.
  by apply: first_variation_open_mass_mono=> x hx; right.
case: (eqVneq m +oo%E)=> [->|hm]; first by rewrite leey.
have hmf : m \is a fin_num by rewrite ge0_fin_numE // ltey.
have hf1 : first_variation_open_mass V G1 \is a fin_num.
  rewrite ge0_fin_numE; first by apply: le_lt_trans h1 _; rewrite ltey.
  exact: first_variation_open_mass_ge0.
have hf2 : first_variation_open_mass V G2 \is a fin_num.
  rewrite ge0_fin_numE; first by apply: le_lt_trans h2 _; rewrite ltey.
  exact: first_variation_open_mass_ge0.
apply/lee_addgt0Pr=> e he.
have he2 : 0 < e / 2 by rewrite divr_gt0.
have [_ [g1 [D1 [[hg1 hs1 hb1] ->]]] ha1] := ub_ereal_sup_adherent he2 hf1.
have [_ [g2 [D2 [[hg2 hs2 hb2] ->]]] ha2] := ub_ereal_sup_adherent he2 hf2.
have hadm : first_variation_admissible (G1 `|` G2) (fun x => g1 x + g2 x)
    (fun x => D1 x + D2 x).
  split; first exact: test_field_add.
  - apply: (@subset_trans _ (spt g1 `|` spt g2)).
      rewrite -closureU; apply: closureS=> x /= hx.
      case: (pselect (g1 x = 0))=> [h0|hn]; last by left.
      by right; move: hx; rewrite h0 add0r.
    by move=> x [hx|hx]; [left; exact: hs1|right; exact: hs2].
  - move=> x; case: (pselect (spt g1 x))=> hx.
    + have hx2 : ~ spt g2 x.
        move=> hx'; have : (G1 `&` G2) x by split; [exact: hs1|exact: hs2].
        by rewrite hd.
      by rewrite (test_field_zero_off_support hx2) addr0; exact: hb1.
    + by rewrite (test_field_zero_off_support hx) add0r; exact: hb2.
have hsum : ((first_variation V D1)%:E + (first_variation V D2)%:E <= m)%E.
  rewrite -EFinD -(first_variation_add hV hg1 hg2).
  by apply: ereal_sup_ubound; exists (fun x => g1 x + g2 x),
    (fun x => D1 x + D2 x).
have ha1' : (first_variation_open_mass V G1 <
    (first_variation V D1)%:E + (e / 2)%:E)%E.
  by rewrite -lteBlDr //; exact: ha1.
have ha2' : (first_variation_open_mass V G2 <
    (first_variation V D2)%:E + (e / 2)%:E)%E.
  by rewrite -lteBlDr //; exact: ha2.
apply: le_trans (leeD (ltW ha1') (ltW ha2')) _.
rewrite -!EFinD in hsum *.
have -> : first_variation V D1 + e / 2 + (first_variation V D2 + e / 2) =
    first_variation V D1 + first_variation V D2 + e by lra.
by rewrite EFinD; exact: leeD2r.
Qed.

(** Source for [total_first_variation_separated]: blueprint al:4.2:lem
    with Federer 2.3.2(9), p. 75: ‖δV‖(A) + ‖δV‖(B) ≤ ‖δV‖(A ∪ B) for sets
    A, B at positive distance. Supporting lemma. *)
Lemma total_first_variation_separated (V : set GB -> \bar R) :
  is_varifold V -> is_metric_separated_measure (total_first_variation V).
Proof.
move=> hV A B [d [hd hAB]].
apply: le_ereal_inf_tmp=> _ [G [hG hABG ->]].
pose NA : set RnM := \bigcup_(a in A) [set x | mdist a x < d / 2].
pose NB : set RnM := \bigcup_(b in B) [set x | mdist b x < d / 2].
have hNA : open NA by apply: bigcup_open=> a _; exact: metric_open_ball_open.
have hNB : open NB by apply: bigcup_open=> b _; exact: metric_open_ball_open.
have hd2 : 0 < d / 2 by rewrite divr_gt0.
have hdis : (G `&` NA) `&` (G `&` NB) = set0.
  apply/seteqP; split=> x // [[_ [a ha hxa]] [_ [b hb hxb]]].
  have h1 := hAB a ha b hb.
  have h2 := metric_triangle a x b.
  rewrite /= in hxa hxb; rewrite (metric_sym x b) in h2.
  by move: h1 h2 hxa hxb; set u := mdist a b; set v := mdist a x;
    set w := mdist b x=> h1 h2 hxa hxb; lra.
have h1 : (total_first_variation V A <=
    first_variation_open_mass V (G `&` NA))%E.
  apply: ereal_inf_lbound; exists (G `&` NA); split=> //.
  - exact: openI.
  - move=> x hx; split; first by apply: hABG; left.
    by exists x=> //=; rewrite mdistxx.
have h2 : (total_first_variation V B <=
    first_variation_open_mass V (G `&` NB))%E.
  apply: ereal_inf_lbound; exists (G `&` NB); split=> //.
  - exact: openI.
  - move=> x hx; split; first by apply: hABG; right.
    by exists x=> //=; rewrite mdistxx.
apply: le_trans (leeD h1 h2) _.
apply: le_trans (first_variation_open_mass_disjoint hV hdis) _.
by apply: first_variation_open_mass_mono=> x [[hx _]|[hx _]].
Qed.

(** Source for [total_first_variation_borel_regular]: Allard 4.2, p. 435,
    and blueprint al:4.2:lem: ‖δV‖ is a Borel regular measure. Open sets
    are measurable by Carathéodory's criterion (Federer 2.3.2(9), p. 75),
    and every set lies in a G_δ set of the same measure. Direct
    formalisation. *)
Theorem total_first_variation_borel_regular (V : set GB -> \bar R) :
  is_varifold V -> is_borel_regular_measure (total_first_variation V).
Proof.
move=> hV; have hm := total_first_variation_is_measure hV.
split.
  exact: (caratheodory_metric_open_measurability_iff hm).2
    (total_first_variation_separated hV).
move=> A; set mA := total_first_variation V A.
case: (eqVneq mA +oo%E)=> [hinf|hfin].
  exists setT; split=> //; split; first exact: open_borel_set openT.
  apply/eqP; rewrite eq_le; apply/andP; split.
  - exact: total_first_variation_mono.
  - by rewrite -/mA hinf leey.
have hf : mA \is a fin_num.
  by rewrite ge0_fin_numE ?ltey //; exact: total_first_variation_ge0.
have hG (j : nat) : exists G : set RnM, [/\ open G, A `<=` G &
    (first_variation_open_mass V G < mA + (j.+1%:R^-1)%:E)%E].
  have hj : 0 < (j.+1%:R : R)^-1 by rewrite invr_gt0 ltr0Sn.
  have [_ [G [hG hAG ->]] hlt] := lb_ereal_inf_adherent hj hf.
  by exists G.
have [G hGP] := choice hG.
exists (\bigcap_(j in [set: nat]) G j); split.
  by move=> x hx j _; have [_ h _] := hGP j; exact: h.
split.
  apply: borel_set_countable_intersection.
  - exact: countableP.
  - by exists 0%N.
  - by move=> j _; apply: open_borel_set; have [] := hGP j.
apply/eqP; rewrite eq_le; apply/andP; split.
  apply: total_first_variation_mono=> x hx j _.
  by have [_ h _] := hGP j; exact: h.
apply/lee_addgt0Pr=> e he.
have [j hj] := allard_tent_radius_small he.
have [hGo hAG hlt] := hGP j.
apply: (@le_trans _ _ (total_first_variation V (G j))).
  by apply: total_first_variation_mono=> x hx; exact: hx j I.
rewrite (total_first_variation_open V hGo); apply: ltW.
by apply: lt_le_trans hlt _; rewrite leeD2l // lee_fin.
Qed.

(** Source for [total_first_variation_largest]: Allard 4.2, p. 435:
    ‖δV‖ is the largest among the monotone set functions with the
    prescribed values on open sets, hence the largest Borel regular measure
    determined by the requirement. Direct formalisation. *)
Lemma total_first_variation_largest (V : set GB -> \bar R)
    (nu : set RnM -> \bar R) :
  (forall A B : set RnM, A `<=` B -> (nu A <= nu B)%E) ->
  (forall G : set RnM, open G -> nu G = first_variation_open_mass V G) ->
  forall A, (nu A <= total_first_variation V A)%E.
Proof.
move=> hmono hopen A; apply: le_ereal_inf_tmp=> _ [G [hG hAG ->]].
by rewrite -(hopen G hG); exact: hmono.
Qed.

(** Source for [first_variation_measure_scale]: Allard 4.2, p. 434: δ
    commutes with multiplication of V by positive numbers. Direct
    formalisation. *)
Lemma first_variation_measure_scale (V : set GB -> \bar R) (c : R)
    (g : Rn -> Rn) (Dg : Rn -> Hom Rn Rn) :
  is_varifold V -> 0 < c -> is_first_variation_test_field setT g Dg ->
  first_variation (measure_scale c V) Dg = c * first_variation V Dg.
Proof.
move=> hV hc hg; have h := first_variation_integral hV hg.
have h' := @measure_scale_integral R GB V (varifold_measure hV) c hc _ _ h.
by rewrite -EFinM in h'; exact: radon_valueP h'.
Qed.

(** Source for [test_field_bounded]: a test field is bounded. Supporting
    lemma. *)
Lemma test_field_bounded (g : Rn -> Rn) (Dg : Rn -> Hom Rn Rn) :
  is_first_variation_test_field setT g Dg ->
  exists M : R, 0 < M /\ forall x, NX (g x) <= M.
Proof.
move=> hg; have hF := first_variation_test_differential hg.
pose f (x : RnM) : R := NX (g x).
have hf : @compactly_supported_continuous_functions R RnM f.
  split.
  - have e : f = (fun x : RnM => mdist (0 : RnM) (g x : RnM)).
      apply: funext=> x; rewrite /f inner_metric_distanceE sub0r.
      by rewrite inner_normN.
    have hgc : continuous (fun x : RnM => (g x : RnM)) :=
      class_one_continuous hF.
    have hmc : continuous (fun y : RnM => (mdist (0 : RnM) y : R)) :=
      @mdist_continuous R RnM (0 : RnM).
    rewrite e=> x.
    exact (continuous_comp (hgc x) (hmc (g x))).
  - apply: (real_function_compact_support_in_closed_set (K := spt g)).
    + exact: test_field_support_compact hg.
    + exact: closed_closure.
    + move=> x hx; rewrite /f (test_field_zero_off_support hx).
      exact: (inner_norm0 hBn).
have [M [hM0 hM]] := compact_support_uniform_bound hf.
exists (M + 1); split; first by rewrite ltr_wpDl.
move=> x; apply: le_trans (ler_norm _) _.
by apply: le_trans (hM x) _; rewrite lerDl.
Qed.

(** Source for [first_variation_bound]: Allard 4.2, p. 435: if
    spt g ⊆ G and |g| ≤ M with 0 < M, then |δV(g)| ≤ M ‖δV‖(G), the value
    of ‖δV‖ on G being given by the supremum. Direct formalisation. *)
Lemma first_variation_bound (V : set GB -> \bar R) (G : set RnM)
    (g : Rn -> Rn) (Dg : Rn -> Hom Rn Rn) (M : R) :
  is_varifold V -> is_first_variation_test_field setT g Dg ->
  spt g `<=` G -> 0 < M -> (forall x, NX (g x) <= M) ->
  ((`|first_variation V Dg|)%:E <=
    M%:E * first_variation_open_mass V G)%E.
Proof.
move=> hV hg hs hM hb.
have hMi : 0 < M^-1 by rewrite invr_gt0.
have hadm (c : R) : `|c| = M^-1 ->
    first_variation_admissible G (fun x => c *: g x) (fun x => c *: Dg x).
  move=> hc; split; first exact: test_field_scale.
  - apply: subset_trans _ hs; apply: closureS=> x /= hx h0; apply: hx.
    by rewrite h0 scaler0.
  - move=> x; rewrite inner_normZ hc mulrC -ler_pdivlMr ?invr_gt0 //.
    by rewrite invrK mul1r.
have hval (c : R) : `|c| = M^-1 ->
    ((c * first_variation V Dg)%:E <= first_variation_open_mass V G)%E.
  move=> hc; rewrite -(first_variation_scale c hV hg).
  apply: ereal_sup_ubound.
  by exists (fun x => c *: g x), (fun x => c *: Dg x); split=> //; exact: hadm.
have h1 := hval M^-1 (gtr0_norm hMi).
have h2 := hval (- M^-1) (eq_trans (normrN _) (gtr0_norm hMi)).
have h3 : ((M^-1 * `|first_variation V Dg|)%:E <=
    first_variation_open_mass V G)%E.
  case: (lerP 0 (first_variation V Dg))=> h0.
  - by rewrite (ger0_norm h0).
  - by rewrite (ltr0_norm h0) mulrN -mulNr.
have -> : (`|first_variation V Dg|)%:E =
    (M%:E * (M^-1 * `|first_variation V Dg|)%:E)%E.
  by rewrite -EFinM mulrA divff ?gt_eqF // mul1r.
by apply: lee_wpmul2l h3; rewrite lee_fin ltW.
Qed.

(** Source for [is_stationary_in]: Allard 4.2, p. 435: V is stationary in
    the open set G if ‖δV‖(G) = 0. Definition. *)
Definition is_stationary_in (V : set GB -> \bar R) (G : set RnM) : Prop :=
  total_first_variation V G = 0%E.

(** Source for [stationary_first_variation_zero]: Allard 4.2, p. 435: V
    is stationary if and only if δV(g) = 0 for every test field g.
    Supporting lemma. *)
Lemma stationary_first_variation_zero (V : set GB -> \bar R) :
  is_varifold V ->
  is_stationary_first_variation V <->
  forall g Dg, is_first_variation_test_field setT g Dg ->
    first_variation V Dg = 0.
Proof.
move=> hV; rewrite stationary_first_variation_simplified_iff.
split=> h g Dg hg.
- exact: (radon_valueP (h g Dg hg)).
- have := first_variation_integral hV hg.
  by rewrite (h g Dg hg).
Qed.

(** Source for [stationary_total_first_variation]: Allard 4.2, p. 435:
    δV = 0 if and only if ‖δV‖(R^n) = 0. Direct formalisation. *)
Theorem stationary_total_first_variation (V : set GB -> \bar R) :
  is_varifold V ->
  is_stationary_first_variation V <-> is_stationary_in V setT.
Proof.
move=> hV; rewrite (stationary_first_variation_zero hV).
rewrite /is_stationary_in (total_first_variation_open V openT).
split=> h.
- apply/eqP; rewrite eq_le first_variation_open_mass_ge0 // andbT.
  apply: ge_ereal_sup=> _ [g [Dg [[hg _ _] ->]]].
  by rewrite (h g Dg hg).
- move=> g Dg hg; have [M [hM hb]] := test_field_bounded hg.
  have := first_variation_bound hV hg (@subsetT _ _) hM hb.
  rewrite h mule0 lee_fin normr_le0=> /eqP.
  by [].
Qed.

End Functional.
