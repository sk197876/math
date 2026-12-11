(** Allard (1972), 4.10(1), pp. 441–442; blueprint al:4.10(1)
    (sections2to5.tex), for varifolds in R^n. If f is continuous, smooth
    near spt ‖V‖ ∩ {x : f(x) = r} ∩ spt g, and χ is the characteristic
    function of {x : r < f(x)}, then
      δV(χ g) = δ(V ⌞ {(x, S) : r < f(x)})(g)
        + lim_{h → 0+} h^{-1} ∫_{{(x, S) : r < f(x) < r + h}}
            S(g(x)) • grad f(x) dV(x, S).
    The proof follows the blueprint: a margin δ with
    spt ‖V‖ ∩ spt g ∩ {x : |f(x) − r| ≤ δ} ⊆ O, the identity for smooth
    profiles φ ∘ f ([slice_smooth_identity], from
    [first_variation_scalar_multiple]), the passage to γ_h by the
    profiles of [allard_slice_profiles] and Lebesgue's bounded convergence
    theorem (Federer 2.4.9), and the passage h → 0+ along sequences.

    Representation. δV(χ g) is ∫ χ(x) g(x) • η(x) d‖δV‖ x for a function
    η with the property 4.3(2), given as a hypothesis (it is supplied by
    [allard_4_3_2]). The function f is a real function on R^n, continuous
    for the metric of R^n; its smoothness near the level set is class ∞ on
    an open set O, with differential Df and gradient grad f on O, as in
    A6's statement of 4.10(2). The limit is the limit at 0 from the right
    of mathcomp-analysis; the integral over {r < f < r + h} is asserted to
    exist for 0 < h < d with some d > 0, since grad f is only specified on
    O. The varifold property of V ⌞ {(x, S) : r < f(x)}, presupposed by
    the blueprint, is part of the conclusion.

    Divergences (proof only). In the blueprint the approximations φ of γ_h
    satisfy φ = 0 on {s ≤ r − δ/2} and φ = 1 on {s ≥ r + δ/2}; the
    profiles used here vanish on {s ≤ r} and equal 1 on {s ≥ r + h} for
    0 < h ≤ δ, so that only the smoothness of f on
    spt ‖V‖ ∩ spt g ∩ {x : r ≤ f(x) ≤ r + h} is used, and their derivatives
    converge at every point (from the appropriate side at r and at r + h).
    The identity is first proved ([slice_superlevel_identity]) for η
    representing δV only on the test fields supported in spt g, the form
    needed for varifolds in open sets (AllardSuperlevelVariationOpen). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology normedtype realfun lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerNormInequalities InnerNormalization HilbertFormCompactness Hom
  RealNormUP RealMetricBackground NormDifferentialUP NormClassOneUP
  NormClassOneDirectionalField NormCompactFunctionBound NormDifferentialLocal
  NormDifferentialLocalAgreement NormRegularity NormRegularityOperations
  NormRegularityLocal DifferentialGradientUP MeasureUP MeasureAlmostUP
  MeasureBasic MeasureAlmostBasic MeasureSupport MeasureRestriction MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral MeasureBoundedConvergence
  PartialFunctionUP PartialFunctionBasic PartialAbsolutePartsGraph
  PartialDominatedConvergence PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic ExtendedRealOrderLimit
  ExtendedIncreasingLimitSupremum RealErrorOrderLimit MeasurableFunctionUP
  MeasurableTotalLimits RealTotalMeasurabilityProjection MeasurableRealEmbedding
  MeasurableAlmostModification ContinuousRealIntegrandMeasurable
  RestrictedIntegralIdentity RealSubsetIntegralGraph TopologicalBorel
  BorelRegularRestriction RadonMeasureUP RadonBorelRegularity
  CountableLocalFiniteMetricRadon CompactSupportFunctionUP
  CompactSupportFunctionLattice FunctionLatticeUP FunctionLatticeLaws
  RealIntegralFunctionalUP ExtendedRealOrderTopology FiniteCoordinates RadonSupport
  HomInner NormRegularityBilinear NormDifferentialScalarProduct
  EuclideanStiefelInnerSplitting OrthonormalFamilies EuclideanClosedSupportTubeNorm
  NormDifferentialLinear ProductInnerDifferential Bilinear InnerProductUP
  NormHigherCurveDerivativeUP NormDifferentialDirectional.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures
  AllardWeakTopology AllardOrthogonalProjectors AllardFirstVariation
  AllardFirstVariationFunctional AllardFirstVariationRepresentation
  AllardVarifoldBlowup AllardZeroSetTangency AllardZeroSetTangencyOpen
  AllardFirstVariationSupportAgreement AllardSliceProfile
  AllardFirstVariationScalarProduct AllardRadialSmoothLocalisation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceMeasure.
Variable R : realType.
Variable T : choiceType.
Variable mu : set T -> \bar R.
Hypothesis measure_mu : is_measure mu.
Local Notation RL := (real_line_metric R).
Local Notation rt := (@real_total_integrand R T).

(** Source for [slice_rt_measurableP]: Federer 2.3.2, p. 73: a real
    function is measurable as an extended real valued function if and only
    if it is measurable as a real valued one. Supporting lemma. *)
Lemma slice_rt_measurableP (F : T -> R) :
  is_measure_measurable_function mu (rt F) <->
  is_measure_measurable_function mu (partial_function_total (F : T -> RL)).
Proof.
split; first exact: real_total_measurability_projection.
move=> measurable_F; have embedded := measurable_total_real_embedding measure_mu measurable_F.
apply: (measurable_function_almost_equal measure_mu embedded).
rewrite /measure_almost_equal /measure_almost_everywhere.
have -> : ~` partial_function_agreement
    (partial_function_total (fun x => ((F x)%:E : extended_real_line R)))
    (rt F) = set0.
  apply/seteqP; split=> x // hx; apply: hx; exists (F x)%:E; split=> //.
  exact/real_total_integrand_graph.
exact: measure_empty measure_mu.
Qed.

(** Source for [slice_almost_integral]: Federer 2.4.4, p. 82: functions
    which agree almost everywhere have the same integral. Supporting
    lemma. *)
Lemma slice_almost_integral (P : set T) (F G : T -> R) a :
  measure_almost_everywhere mu P -> (forall x, P x -> F x = G x) ->
  is_measure_integral mu (rt F) a -> is_measure_integral mu (rt G) a.
Proof.
move=> ae agree integral; apply: (measure_integral_almost_equal measure_mu integral).
apply: (measure_almost_everywhere_mono measure_mu _ ae)=> x Px.
exists (F x)%:E; split; first exact/real_total_integrand_graph.
by apply/real_total_integrand_graph; rewrite agree.
Qed.

(** Source for [slice_limit_measurable]: Federer 2.3.2(6), pp. 73–74:
    a function which is almost everywhere the pointwise limit of
    measurable functions is measurable; here the sequences are eventually
    constant. Supporting lemma. *)
Lemma slice_limit_measurable (F : nat -> T -> R) (G : T -> R) (P : set T) :
  (forall j, is_measure_measurable_function mu (rt (F j))) ->
  measure_almost_everywhere mu P ->
  (forall x, P x -> exists N, forall j, (N <= j)%N -> F j x = G x) ->
  is_measure_measurable_function mu (rt G).
Proof.
move=> measurable_F ae eventually; apply/slice_rt_measurableP.
apply: (measurable_total_functions_almost_limit (f := fun j x => (F j x : RL))
  measure_mu _ ae).
  by move=> j; apply/slice_rt_measurableP.
move=> x Px; have [N equal] := eventually x Px.
by apply: cvg_near_cst; exists N=> // j /= Nj; exact: equal.
Qed.

(** Source for [slice_dominated_limit]: Lebesgue's bounded convergence
    theorem, Federer 2.4.9, p. 85, for real functions which are almost
    everywhere dominated by a summable function and eventually equal to
    their limit. Supporting lemma. *)
Lemma slice_dominated_limit (F : nat -> T -> R) (G H : T -> R) (P : set T) :
  summable_real_functions mu H ->
  (forall j, is_measure_measurable_function mu (rt (F j))) ->
  measure_almost_everywhere mu P ->
  (forall x, P x -> (forall j, `|F j x| <= H x) /\
    exists N, forall j, (N <= j)%N -> F j x = G x) ->
  exists (a : nat -> R) (b : R),
    [/\ forall j, is_measure_integral mu (rt (F j)) (a j)%:E,
      is_measure_integral mu (rt G) b%:E &
      extended_order_limit (fun j => (a j)%:E) b%:E].
Proof.
move=> summable_H measurable_F ae bounds.
have measurable_G := slice_limit_measurable measurable_F ae (fun x Px => (bounds x Px).2).
have dominated j : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (rt (F j))) (rt H)).
  apply: (measure_almost_everywhere_mono measure_mu _ ae)=> x Px.
  exists (`|F j x|)%:E, (H x)%:E; split.
  - exists (F j x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  - split; first exact/real_total_integrand_graph.
    by rewrite lee_fin; exact: (bounds x Px).1.
have converge : measure_almost_everywhere mu
    (partial_extended_convergence_locus (fun j => rt (F j)) (rt G)).
  apply: (measure_almost_everywhere_mono measure_mu _ ae)=> x Px.
  exists (fun j => (F j x)%:E), (G x)%:E; split.
    by move=> j; exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  have [N equal] := (bounds x Px).2.
  apply: real_error_extended_order_limit=> e positive_e; exists N=> j Nj.
  by rewrite equal // subrr normr0.
have [a [e [b [integral_F [integral_G [_ [_ limit]]]]]]] :=
  measure_bounded_convergence measure_mu summable_H measurable_F measurable_G
    dominated converge.
by exists a, b; split.
Qed.

End SliceMeasure.

Section SuperlevelVariation.
Variable R : realType.
Variables n k : nat.
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation KB := (@compactly_supported_continuous_functions R GB).
Local Notation hAbs := (scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation e := (@coordinate_basis R n).
Local Notation dvi := (@simplified_first_variation_integrand R n k).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation RL := (real_line_metric R).
Local Notation rt := (@real_total_integrand R GB).
Local Notation spt_weight V := (measure_support (varifold_weight V)).
Local Notation spt g := (closure [set y : X | g y <> (0 : E)]).

Local Lemma coefE (a t : R) : coef a t = t * a.
Proof. by []. Qed.

(** Source for [slice_margin]: Allard 4.10(1), proof, p. 442: if K is
    compact, O is open, f is continuous at the points of K and
    K ∩ {x : f(x) = r} ⊆ O, then
    K ∩ {x : |f(x) − r| ≤ δ} ⊆ O for some δ > 0. Supporting lemma. *)
Lemma slice_margin (K O : set X) (f : X -> R) (r : R) :
  compact K -> open O -> (forall x, K x -> {for x, continuous (f : X -> RL)}) ->
  K `&` [set x | f x = r] `<=` O ->
  exists2 d : R, 0 < d & K `&` [set x | `|f x - r| <= d] `<=` O.
Proof.
move=> compact_K open_O continuous_f level_O.
pose L := K `&` ~` O.
have compact_L : compact L by apply: compact_closedI=> //; exact: open_closedC.
have cover x : L x -> \forall y \near x & j \near \oo, j.+1%:R^-1 < `|f y - r|.
  move=> [Kx notOx].
  have fx : f x != r by apply/eqP=> fxr; apply: notOx; exact: level_O.
  pose c := `|f x - r| / 2.
  have positive_c : 0 < c by rewrite divr_gt0 // normr_gt0 subr_eq0.
  have near_x : \forall y \near x, c < `|f y - r|.
    have cvg_f : (f : X -> R^o) @ x --> f x := continuous_f x Kx.
    move/cvgrPdist_lt: cvg_f=> /(_ c positive_c).
    apply: filterS=> y close.
    have close' : `|f x - f y| < c := close.
    have := ler_distD (f y) (f x) r.
    rewrite /c in close' *; lra.
  have [N large] : exists N : nat, c^-1 < N%:R.
    exists (Num.truncn c^-1).+1; exact: truncnS_gt.
  exists ([set y | c < `|f y - r|], [set j : nat | j.+1%:R^-1 < c]).
    split=> //; exists N=> // j /= Nj.
    rewrite invf_plt ?posrE ?ltr0n //; apply: (lt_le_trans large).
    by rewrite ler_nat; exact: leqW.
  by move=> [y j] /= [cy jc]; exact: lt_trans jc cy.
have [N _ inside] := (compact_near_coveringP L).1 compact_L nat \oo
  (fun j y => j.+1%:R^-1 < `|f y - r|) _ cover.
exists N.+1%:R^-1; first by rewrite invr_gt0 ltr0n.
move=> x [Kx small]; apply: contrapT=> notOx.
have := inside N (leqnn N) x (conj Kx notOx).
by rewrite /= ltNge small.
Qed.

(** Source for [slice_projector_norm]: Allard 2.3(2), p. 422:
    |S(w)| ≤ |w| for an orthogonal projector S, since
    |S(w)|^2 = S(w) • w ≤ |S(w)| |w|. Supporting lemma. *)
Lemma slice_projector_norm (z : GB) (w : E) :
  N ((set_val z.2 : Hom E E) w) <= N w.
Proof.
have square := allard_2_3_2 (projection_grassmannP z.2) w.
have cauchy := inner_cauchy_upper P ((set_val z.2 : Hom E E) w) w.
have positive_S := inner_norm_nonnegative P ((set_val z.2 : Hom E E) w).
have positive_w := inner_norm_nonnegative P w.
rewrite -square in cauchy; nra.
Qed.

(** Source for [slice_differential_bound]: Federer 3.1.1, p. 211, and
    2.2.6: the differential of a map of class 1 on O is bounded on the
    compact subsets of O. Supporting lemma. *)
Lemma slice_differential_bound (O K : set X) (f : X -> R^o) (Df : E -> Hom E R^o) :
  compact K -> K `<=` O -> norm_class_all_orders hN hAbs O f ->
  (forall x, O x -> has_norm_differential N abs O f x (Df x)) ->
  exists2 B : R, 0 <= B & forall x, K x -> forall v, `|Df x v| <= B * N v.
Proof.
move=> compact_K K_O class_f diff_f.
have [D field] := (norm_class_firstP hN hAbs O f).1 (class_f 1%N).
have D_Df x : O x -> D x = Df x.
  move=> Ox; exact: (norm_differential_unique hN hAbs
    (norm_class_one_differential field Ox) (diff_f x Ox)).
have compact_K' := (inner_norm_compact_topology_iff P K).1 compact_K.
have bound i : exists M : R, 0 < M /\ forall x, K x -> `|Df x (e i)| <= M.
  have [M [positive_M bounded]] := norm_class_zero_compact_bounded hAbs compact_K' K_O
    (norm_class_one_directional_continuous hN hAbs (e i) field).
  by exists M; split=> // x Kx; rewrite -(D_Df x (K_O x Kx)); exact: bounded.
have /fin_all_exists [M hM] := bound.
exists (\sum_i M i); first by apply: sumr_ge0=> i _; exact: ltW (hM i).1.
move=> x Kx v; rewrite coordinate_gradientE.
apply: le_trans (inner_cauchy P _ v) _.
apply: ler_wpM2r; first exact: inner_norm_nonnegative.
rewrite /coordinate_gradient.
apply: (big_ind2 (fun (u : E) (b : R) => N u <= b)).
- by rewrite (inner_norm0 P).
- move=> u1 b1 u2 b2 bound1 bound2.
  exact: le_trans (inner_norm_triangle P u1 u2) (lerD bound1 bound2).
- move=> i _; rewrite (inner_normZ P).
  rewrite (orthonormal_norm1 P (@euclidean_coordinate_orthonormal_family R n) i) mulr1.
  exact: (hM i).2.
Qed.

(** Source for [slice_restrict_varifold]: Allard 3.1, p. 429, and
    Federer 2.2.3, p. 62: the restriction of a varifold V in R^n to a
    Borel subset of G_k(R^n) is a varifold. Supporting lemma. *)
Lemma slice_restrict_varifold (V : set GB -> \bar R) (A : set GB) :
  is_varifold V -> borel_set A -> is_varifold (measure_restrict V A).
Proof.
move=> [measure_V radon_V] borel_A.
have measure_VA := measure_restrict_is_measure measure_V A.
have regular_VA := borel_regular_restrict_borel measure_V
  (radon_borel_regular measure_V radon_V) borel_A.
have finite_VA K : compact K -> (measure_restrict V A K < +oo)%E.
  move=> compact_K; apply: le_lt_trans (radon_compact_finite radon_V compact_K).
  by apply: (measure_mono measure_V)=> z [].
have [D [countable_D dense_D]] := @grassmann_bundle_separable R n k.
have [C [U [compact_C [open_U [cover_C cover_U]]]]] :=
  @separable_locally_compact_compact_open_cover R GB D countable_D dense_D
    (radon_locally_compact radon_V).
split=> //.
apply: (@countable_locally_finite_metric_radon R GB _ C U measure_VA regular_VA
  (radon_locally_compact radon_V) finite_VA compact_C cover_C)=> //.
move=> j; split; first exact: (open_U j).1.
apply: le_lt_trans (finite_VA _ (compact_C j)).
exact: (measure_mono measure_VA) (open_U j).2.
Qed.

(** Source for [slice_ramp_range]: Allard 4.10(1), proof, p. 442:
    0 ≤ γ_h ≤ 1. Supporting lemma. *)
Lemma slice_ramp_range (r h s : R) : 0 <= allard_slice_ramp r h s <= 1.
Proof.
rewrite /allard_slice_ramp; apply/andP; split; last by rewrite ge_min lexx.
by rewrite le_min ler01 le_max lexx.
Qed.

(** Source for [slice_ramp_low]: Allard 4.10(1), proof, p. 442:
    γ_h(s) = 0 for s ≤ r. Supporting lemma. *)
Lemma slice_ramp_low (r h s : R) : 0 < h -> s <= r -> allard_slice_ramp r h s = 0.
Proof.
move=> positive_h low.
have nonpositive : (s - r) / h <= 0 by rewrite pmulr_lle0 ?invr_gt0 // subr_le0.
by rewrite /allard_slice_ramp (max_l nonpositive) (min_r ler01).
Qed.

(** Source for [slice_ramp_high]: Allard 4.10(1), proof, p. 442:
    γ_h(s) = 1 for s ≥ r + h. Supporting lemma. *)
Lemma slice_ramp_high (r h s : R) : 0 < h -> r + h <= s -> allard_slice_ramp r h s = 1.
Proof.
move=> positive_h high.
have large : 1 <= (s - r) / h by rewrite ler_pdivlMr // mul1r; lra.
by rewrite /allard_slice_ramp (max_r (le_trans ler01 large)) (min_l large).
Qed.

(** Source for [slice_ramp_continuous]: γ_h is continuous.
    Supporting lemma. *)
Lemma slice_ramp_continuous (r h : R) : continuous (allard_slice_ramp r h : R^o -> R^o).
Proof.
move=> s.
have ramp : allard_slice_ramp r h = (fun _ : R^o => 1 : R^o) \min
    ((fun _ : R^o => 0 : R^o) \max (fun t : R^o => (t - r) / h)) by [].
rewrite ramp; apply: continuous_min; first exact: cst_continuous.
apply: continuous_max; first exact: cst_continuous.
apply: (@continuousM _ _ (fun t : R^o => t - r) (fun _ => h^-1)); last exact: cst_continuous.
by apply: (@cvgB _ _ _ _ _ (fun t : R^o => t) (fun _ => r)); [exact: cvg_id | exact: cvg_cst].
Qed.

(** Source for [slice_scalar_multiple]: Allard 4.10(1), proof, p. 442, and
    2.3(1)(4), p. 422: δV(ψ g) = ∫ ψ(x) Dg(x) • S + Dψ(x)(S(g(x))) dV(x, S)
    when ψ is smooth near spt ‖V‖ ∩ spt g; η need only represent δV on the
    test fields supported in spt g. The proof is that of
    [first_variation_scalar_multiple]. Supporting lemma. *)
Lemma slice_scalar_multiple (V : set GB -> \bar R) (eta : E -> E)
    (g : E -> E) (Dg : E -> Hom E E) (psi : E -> R^o) (Dpsi : E -> Hom E R^o)
    (O : set X) :
  is_varifold V ->
  (forall g' Dg', is_first_variation_test_field setT g' Dg' ->
    closure [set y : X | g' y <> 0] `<=` closure [set y : X | g y <> 0] ->
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x => dot (g' x) (eta x))) (first_variation V Dg')%:E) ->
  is_first_variation_test_field setT g Dg -> open O ->
  spt_weight V `&` closure [set y : X | g y <> 0] `<=` O ->
  norm_class_all_orders hN hAbs O psi ->
  (forall x, O x -> has_norm_differential N abs O psi x (Dpsi x)) ->
  exists a : R,
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x => psi x * dot (g x) (eta x))) a%:E /\
    is_measure_integral V
      (real_total_integrand (fun z : GB =>
        psi z.1 * dvi Dg z + Dpsi z.1 ((set_val z.2 : Hom E E) (g z.1)))) a%:E.
Proof.
move=> varifold_V rep test_g open_O K_O class_psi diff_psi.
have [measure_V _] := varifold_V.
pose Sg := closure [set y : X | g y <> 0].
have compact_K : compact (spt_weight V `&` Sg).
  rewrite setIC; apply: compact_closedI; last exact: measure_support_closed.
  exact: (test_field_support_compact test_g).
have [zeta [Dzeta [H [K' [M [[open_H [K_H one_H]] [compact_K' [K'_O off_K']]
    _ [class_zeta diff_zeta] _]]]]]] :=
  @allard_radial_smooth_localisation R n O _ open_O compact_K K_O.
pose chi x : R^o := zeta x * psi x.
have class_chi_O : norm_class_all_orders hN hAbs O chi.
  move=> j; apply: (norm_class_scalar_product (hNY := hAbs)); last exact: class_psi j.
  apply: (norm_class_open_restriction (fun _ _ => I)); last exact: class_zeta j.
  by move=> x Ox; exact: open_norm_domain_interior open_O Ox.
have closed_K' : closed K' := compact_closed (@metric_hausdorff R X) compact_K'.
have spt_chi : closure [set x : X | chi x != 0] `<=` O.
  move=> x hx; apply: K'_O.
  have sub : [set x : X | chi x != 0] `<=` K'.
    move=> y chi_y; apply: contrapT=> off_y; move: chi_y.
    by rewrite /chi /= (off_K' y off_y).1 mul0r eqxx.
  by have := closureS sub hx; rewrite -((closure_id K').1 closed_K').
have class_chi := test_function_zero_extension_class open_O class_chi_O spt_chi.
have [Dchi field_chi] := (norm_class_firstP hN hAbs setT chi).1 (class_chi 1%N).
have diff_chi x : has_norm_differential N abs setT chi x (Dchi x).
  exact: (norm_class_one_differential (a := x) field_chi I).
have open_HO : open (H `&` O) := openI open_H open_O.
have Dchi_Dpsi x : (H `&` O) x -> Dchi x = Dpsi x.
  move=> HOx; have interior_x := open_norm_domain_interior open_HO HOx.
  apply: (norm_differential_unique hN hAbs
    (norm_differential_restrict (fun _ _ => I) interior_x (diff_chi x))).
  apply: (norm_differential_domain_agreement (f := psi) hN).
    by move=> y [Hy _]; rewrite /chi one_H // mul1r.
  exact: (norm_differential_restrict (fun y => @proj2 _ _) interior_x (diff_psi x HOx.2)).
have test_chig := test_field_product class_chi diff_chi test_g.
exists (first_variation V (fun x =>
  scalar_vector_product_linear_term (chi x) (g x) (Dchi x) (Dg x))).
have on_spt x : spt_weight V x -> Sg x -> chi x = psi x /\ Dchi x = Dpsi x.
  move=> spt_x Sg_x; have Hx : H x := K_H x (conj spt_x Sg_x).
  split; first by rewrite /chi one_H // mul1r.
  exact: Dchi_Dpsi (conj Hx (K_O x (conj spt_x Sg_x))).
have off_spt x : ~ Sg x -> g x = 0 /\ Dg x = 0.
  move=> off_x; split; last exact: (test_field_differential_support test_g off_x).
  by apply: contrapT=> gx; apply: off_x; exact: subset_closure.
split.
- have measure_var := total_first_variation_is_measure varifold_V.
  have spt_chig : closure [set y : X | chi y *: g y <> 0] `<=` Sg.
    apply: closureS=> y chig_y gy; apply: chig_y.
    by rewrite /= gy scaler0.
  apply: (measure_integral_almost_equal measure_var (rep _ _ test_chig spt_chig)).
  apply: (measure_almost_everywhere_mono measure_var _
    (total_first_variation_support_null varifold_V))=> x spt_x.
  exists (dot (chi x *: g x) (eta x))%:E.
  split; first exact/real_total_integrand_graph.
  apply/real_total_integrand_graph; congr (_%:E).
  rewrite (bilZl (inner_bilinear P)).
  case: (pselect (Sg x))=> [Sg_x|off_x].
    by rewrite (on_spt x spt_x Sg_x).1.
  rewrite (off_spt x off_x).1 (bil0l (inner_bilinear P)) mulr0.
  by symmetry; exact: mulr0.
- have integral := first_variation_integral varifold_V test_chig.
  rewrite /has_simplified_first_variation_value in integral.
  apply: (measure_integral_almost_equal measure_V integral).
  apply: (measure_almost_everywhere_mono measure_V _
    (varifold_support_almost_everywhere varifold_V))=> z spt_z.
  exists (dvi (fun x =>
    scalar_vector_product_linear_term (chi x) (g x) (Dchi x) (Dg x)) z)%:E.
  split; first exact/real_total_integrand_graph.
  apply/real_total_integrand_graph; congr (_%:E).
  rewrite (@allard_first_variation_scalar_product_integrand R n k chi g Dchi Dg z).
  case: (pselect (Sg z.1))=> [Sg_z|off_z].
    by have [-> ->] := on_spt z.1 spt_z Sg_z.
  have [g0 Dg0] := off_spt z.1 off_z.
  rewrite g0 !linear0.
  have -> : dvi Dg z = 0.
    rewrite /simplified_first_variation_integrand Dg0.
    exact: (bil0l (inner_bilinear (hom_inner_productP _ _ _))).
  by rewrite !mulr0.
Qed.

(** Source for [slice_smooth_identity]: Allard 4.10(1), proof, p. 442,
    first display: if φ is smooth, φ = 0 on {s : s ≤ r}, φ = 1 on
    {s : s ≥ r + h}, and f is smooth on an open set containing
    spt ‖V‖ ∩ spt g ∩ {x : r ≤ f(x) ≤ r + h}, then
      ∫ φ(f(x)) g(x) • η(V; x) d‖δV‖ x
        = ∫ φ(f(x)) Dg(x) • S + φ'(f(x)) Df(x)(S(g(x))) dV(x, S),
    both integrals existing. Supporting lemma. *)
Lemma slice_smooth_identity (V : set GB -> \bar R) (eta : E -> E) (f : X -> R^o)
    (r h : R) (g : E -> E) (Dg : E -> Hom E E) (O : set X) (Df : E -> Hom E R^o)
    (phi phi' : R^o -> R^o) :
  is_varifold V ->
  (forall g' Dg', is_first_variation_test_field setT g' Dg' -> spt g' `<=` spt g ->
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x => dot (g' x) (eta x))) (first_variation V Dg')%:E) ->
  is_first_variation_test_field setT g Dg -> continuous (f : X -> RL) -> open O ->
  norm_class_all_orders hN hAbs O f ->
  (forall x, O x -> has_norm_differential N abs O f x (Df x)) ->
  spt_weight V `&` spt g `&` [set x | r <= f x <= r + h] `<=` O ->
  allard_slice_smooth phi phi' ->
  (forall s, s <= r -> phi s = 0 /\ phi' s = 0) ->
  (forall s, r + h <= s -> phi s = 1 /\ phi' s = 0) ->
  exists a : R,
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x : X => phi (f x) * dot (g x) (eta x))) a%:E /\
    is_measure_integral V (rt (fun z : GB => phi (f z.1) * dvi Dg z +
      phi' (f z.1) * Df z.1 ((set_val z.2 : Hom E E) (g z.1)))) a%:E.
Proof.
move=> varifold_V rep test_g continuous_f open_O class_f diff_f margin [class_phi diff_phi]
  low high.
have continuous_f' : continuous (f : X -> R^o) := continuous_f.
have open_pre (D : set R^o) : open D -> open [set x : X | D (f x)].
  by move=> open_D; apply: open_comp=> // x _; exact: continuous_f'.
pose below := [set x : X | f x < r].
pose above := [set x : X | r + h < f x].
have open_below : open below := open_pre _ (open_lt (y := r)).
have open_above : open above := open_pre _ (open_gt (y := r + h)).
pose O' := O `|` below `|` above.
have open_O' : open O' by apply: openU; first apply: openU.
have K_O' : spt_weight V `&` spt g `<=` O'.
  move=> x [spt_x g_x]; case: (ltrP (f x) r)=> [below_x|lo]; first by left; right.
  case: (ltrP (r + h) (f x))=> [above_x|hi]; first by right.
  by left; left; apply: margin; split=> //; apply/andP.
have other x : O' x -> ~ O x -> below x \/ above x.
  by move=> [[Ox|below_x]|above_x] notOx; [case: notOx | left | right].
pose psi (x : X) : R^o := phi (f x).
have class_psi : norm_class_all_orders hN hAbs O' psi.
  move=> j; apply: norm_class_local=> a O'a.
  case: (pselect (O a))=> [Oa|notOa].
    exists O; split=> //; split; first by move=> x Ox; left; left.
    exact: (norm_class_compose_on (B := setT) (fun _ _ => Logic.I) (class_f j) (class_phi j)).
  case: (other a O'a notOa)=> [below_a|above_a].
    exists below; split=> //; split; first by move=> x below_x; left; right.
    apply: (norm_class_domain_agreement (f := fun _ => 0)).
      by move=> x below_x; rewrite /psi (low _ (ltW below_x)).1.
    by apply: norm_class_constant=> x below_x; exact: open_norm_domain_interior.
  exists above; split=> //; split; first by move=> x above_x; right.
  apply: (norm_class_domain_agreement (f := fun _ => 1)).
    by move=> x above_x; rewrite /psi (high _ (ltW above_x)).1.
  by apply: norm_class_constant=> x above_x; exact: open_norm_domain_interior.
pose Dpsi x := hom_comp (coef (phi' (f x))) (Df x).
have extend (U : set X) x L : open U -> U x -> U `<=` O' ->
    has_norm_differential N abs U psi x L -> has_norm_differential N abs O' psi x L.
  move=> open_U Ux U_O' diff_U.
  have [d [positive_d inside]] := open_norm_domain_interior open_U Ux.
  apply: (norm_differential_local_agreement (r := d) hN _ _ _ diff_U)=> // v small.
  by split=> [Uv|_]; [exact: U_O' | exact: inside].
have constant (U : set X) x (c : R) : open U -> U x -> (forall y, U y -> psi y = c) ->
    has_norm_differential N abs U psi x 0.
  move=> open_U Ux value.
  have zero := @norm_differential_constant R E R^o N abs hN hAbs U x c
    (open_norm_domain_interior open_U Ux).
  by apply: (norm_differential_domain_agreement hN _ zero)=> y Uy; rewrite value.
have coef_zero (L : Hom E R^o) : hom_comp (coef 0) L = 0.
  by apply: hom_ext=> v; rewrite hom_compE coefE mulr0.
have diff_psi x : O' x -> has_norm_differential N abs O' psi x (Dpsi x).
  move=> O'x; case: (pselect (O x))=> [Ox|notOx].
    apply: (extend O)=> //; first by move=> y Oy; left; left.
    exact: (norm_differential_compose_on hN hAbs hAbs (B := setT) (fun _ _ => Logic.I) (diff_f x Ox)
      (diff_phi (f x))).
  case: (other x O'x notOx)=> [below_x|above_x].
    rewrite /Dpsi (low _ (ltW below_x)).2 coef_zero.
    apply: (extend below)=> //; first by move=> y below_y; left; right.
    by apply: (constant _ _ 0)=> // y below_y; rewrite /psi (low _ (ltW below_y)).1.
  rewrite /Dpsi (high _ (ltW above_x)).2 coef_zero.
  apply: (extend above)=> //; first by move=> y above_y; right.
  by apply: (constant _ _ 1)=> // y above_y; rewrite /psi (high _ (ltW above_y)).1.
have [a [integral_var integral_V]] :=
  slice_scalar_multiple varifold_V rep test_g open_O' K_O' class_psi diff_psi.
exists a; split=> //.
suff -> : (fun z : GB => phi (f z.1) * dvi Dg z +
    phi' (f z.1) * Df z.1 ((set_val z.2 : Hom E E) (g z.1))) =
  (fun z : GB => psi z.1 * dvi Dg z + Dpsi z.1 ((set_val z.2 : Hom E E) (g z.1))) by [].
by apply: funext=> z; rewrite /Dpsi hom_compE coefE [_ * phi' _]mulrC.
Qed.

(** Source for [slice_ramp_identity]: Allard 4.10(1), proof, p. 442: the
    identity of [slice_smooth_identity] holds with φ = γ_h and
    φ' = h^{-1} on (r, r + h), φ' = 0 elsewhere; the γ_h are approximated
    by the profiles of [allard_slice_profiles], and both sides converge by
    Lebesgue's bounded convergence theorem, Federer 2.4.9. Here B bounds
    Df on the set where the derivative of the profiles may differ from
    zero. Supporting lemma. *)
Lemma slice_ramp_identity (V : set GB -> \bar R) (eta : E -> E) (f : X -> R^o)
    (r h B : R) (g : E -> E) (Dg : E -> Hom E E) (O : set X) (Df : E -> Hom E R^o) :
  is_varifold V ->
  (forall g' Dg', is_first_variation_test_field setT g' Dg' -> spt g' `<=` spt g ->
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x => dot (g' x) (eta x))) (first_variation V Dg')%:E) ->
  is_first_variation_test_field setT g Dg -> continuous (f : X -> RL) -> open O ->
  norm_class_all_orders hN hAbs O f ->
  (forall x, O x -> has_norm_differential N abs O f x (Df x)) ->
  0 < h -> spt_weight V `&` spt g `&` [set x | r <= f x <= r + h] `<=` O -> 0 <= B ->
  (forall x, (spt_weight V `&` spt g `&` [set x | r <= f x <= r + h]) x ->
    forall v, `|Df x v| <= B * N v) ->
  exists a : R,
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x : X =>
        allard_slice_ramp r h (f x) * dot (g x) (eta x))) a%:E /\
    is_measure_integral V (rt (fun z : GB => allard_slice_ramp r h (f z.1) * dvi Dg z +
      allard_slice_ramp_derivative r h (f z.1) *
        Df z.1 ((set_val z.2 : Hom E E) (g z.1)))) a%:E.
Proof.
move=> varifold_V rep test_g continuous_f open_O class_f diff_f positive_h margin
  positive_B bound_Df.
have [phi [phi' [C [positive_C [smooth low high bounds eventually]]]]] :=
  allard_slice_profiles r positive_h.
have /choice [c identity] : forall j, exists c : R,
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x : X => phi j (f x) * dot (g x) (eta x))) c%:E /\
    is_measure_integral V (rt (fun z : GB => phi j (f z.1) * dvi Dg z +
      phi' j (f z.1) * Df z.1 ((set_val z.2 : Hom E E) (g z.1)))) c%:E.
  move=> j; exact: (slice_smooth_identity varifold_V rep test_g continuous_f open_O
    class_f diff_f margin (smooth j) (low j) (high j)).
have measure_var := total_first_variation_is_measure varifold_V.
have [measure_V radon_V] := varifold_V.
have summable_eta : summable_real_functions (total_first_variation V)
    (fun x : X => `|dot (g x) (eta x)|).
  apply: (summable_real_absolute measure_var).
  by exists (first_variation V Dg); exact: rep _ _ test_g (fun x hx => hx).
have control1 (x : X) : setT x ->
    (forall j, `|phi j (f x) * dot (g x) (eta x)| <= `|dot (g x) (eta x)|) /\
    exists M, forall j, (M <= j)%N -> phi j (f x) * dot (g x) (eta x) =
      allard_slice_ramp r h (f x) * dot (g x) (eta x).
  move=> _; split.
    by move=> j; rewrite normrM ler_piMl ?normr_ge0 // (bounds j (f x)).1.
  have [M equal] := eventually (f x).
  by exists M=> j Mj; rewrite (equal j Mj).1.
have [a1 [b1 [integral1 limit_integral1 limit1]]] := slice_dominated_limit measure_var
  summable_eta (fun j => (identity j).1.1) (measure_almost_everywhere_true measure_var)
  control1.
pose H (z : GB) := `|dvi Dg z| + C / h * (B * N (g z.1)).
have K_H : KB H.
  have lattice := @compactly_supported_continuous_functions_lattice R GB.
  have K_dvi := first_variation_integrand_K k test_g.
  have K_abs : KB (fun z => `|dvi Dg z|).
    have sum := function_lattice_add lattice (function_lattice_positive_part lattice K_dvi)
      (function_lattice_negative_part lattice K_dvi).
    suff -> : (fun z => `|dvi Dg z|) =
      (fun z => Order.max (dvi Dg z) 0 + Order.max (- dvi Dg z) 0) by [].
    apply: funext=> z; case: (lerP 0 (dvi Dg z))=> sign.
      by rewrite max_r ?oppr_le0 // addr0 ger0_norm.
    by rewrite max_l ?oppr_ge0 ?(ltW sign) // add0r ltr0_norm.
  have K_g := varifold_lift_K k (test_field_norm_K test_g).
  have positive_Ch : 0 <= C / h by rewrite divr_ge0 // ltW.
  exact: (function_lattice_add lattice K_abs (function_lattice_scale lattice positive_Ch
    (function_lattice_scale lattice positive_B K_g))).
have summable_H : summable_real_functions V H.
  by exists (radon_value V H); exact: radon_value_integral measure_V radon_V H K_H.
have control2 (z : GB) : spt_weight V z.1 ->
    (forall j, `|phi j (f z.1) * dvi Dg z +
      phi' j (f z.1) * Df z.1 ((set_val z.2 : Hom E E) (g z.1))| <= H z) /\
    exists M, forall j, (M <= j)%N -> phi j (f z.1) * dvi Dg z +
      phi' j (f z.1) * Df z.1 ((set_val z.2 : Hom E E) (g z.1)) =
      allard_slice_ramp r h (f z.1) * dvi Dg z +
      allard_slice_ramp_derivative r h (f z.1) * Df z.1 ((set_val z.2 : Hom E E) (g z.1)).
  move=> spt_z; split.
    move=> j; apply: le_trans (ler_normD _ _) _; apply: lerD.
      by rewrite normrM ler_piMl ?normr_ge0 // (bounds j (f z.1)).1.
    have nonnegative : 0 <= C / h * (B * N (g z.1)).
      apply: mulr_ge0; first by rewrite divr_ge0 // ltW.
      exact: mulr_ge0 positive_B (inner_norm_nonnegative P _).
    case: (eqVneq (phi' j (f z.1)) 0)=> [zero|nonzero].
      by rewrite zero mul0r normr0.
    have range : r <= f z.1 <= r + h.
      apply/andP; split.
        rewrite leNgt; apply/negP=> below; move: nonzero.
        by rewrite (low j _ (ltW below)).2 eqxx.
      rewrite leNgt; apply/negP=> above; move: nonzero.
      by rewrite (high j _ (ltW above)).2 eqxx.
    case: (pselect (g z.1 = 0))=> [g0|g_nonzero].
      have -> : Df z.1 ((set_val z.2 : Hom E E) (g z.1)) = 0 by rewrite g0 !linear0.
      by rewrite mulr0 normr0.
    have K_z : (spt_weight V `&` spt g `&` [set x | r <= f x <= r + h]) z.1.
      by split=> //; split=> //; exact: subset_closure.
    rewrite normrM; apply: ler_pM; [exact: normr_ge0 | exact: normr_ge0 | |].
      exact: (bounds j _).2.
    apply: le_trans (bound_Df _ K_z _) _; apply: ler_wpM2l=> //.
    exact: slice_projector_norm.
  have [M equal] := eventually (f z.1).
  by exists M=> j Mj; have [-> ->] := equal j Mj.
have [a2 [b2 [integral2 limit_integral2 limit2]]] := slice_dominated_limit measure_V
  summable_H (fun j => (identity j).2.1) (varifold_support_almost_everywhere varifold_V)
  control2.
have a1_c : a1 = c.
  by apply: funext=> j; apply: EFin_inj; exact: measure_integral_unique (integral1 j)
    (identity j).1.
have a2_c : a2 = c.
  by apply: funext=> j; apply: EFin_inj; exact: measure_integral_unique (integral2 j)
    (identity j).2.
rewrite a1_c in limit1; rewrite a2_c in limit2.
have b1_b2 := extended_order_limit_unique limit1 limit2.
exists b1; split=> //.
by have -> : b1 = b2 by apply: EFin_inj.
Qed.

(** Source for [slice_abs_K]: Federer 2.5.13, p. 106: K(G_k(R^n)) is a
    function lattice, hence |q| = max{q, 0} + max{−q, 0} ∈ K(G_k(R^n))
    for q ∈ K(G_k(R^n)). Supporting lemma. *)
Lemma slice_abs_K (q : GB -> R) : KB q -> KB (fun z => `|q z|).
Proof.
move=> K_q; have lattice := @compactly_supported_continuous_functions_lattice R GB.
have sum := function_lattice_add lattice (function_lattice_positive_part lattice K_q)
  (function_lattice_negative_part lattice K_q).
suff -> : (fun z => `|q z|) = (fun z => Order.max (q z) 0 + Order.max (- q z) 0) by [].
apply: funext=> z; case: (lerP 0 (q z))=> sign.
  by rewrite max_r ?oppr_le0 // addr0 ger0_norm.
by rewrite max_l ?oppr_ge0 ?(ltW sign) // add0r ltr0_norm.
Qed.

(** Source for [slice_lift_integral]: Allard 4.10(1), proof, p. 442, and
    Federer 2.4.9: if c is continuous and |c| ≤ 1, then
    ∫ c(f(x)) Dg(x) • S dV(x, S) exists. Supporting lemma. *)
Lemma slice_lift_integral (V : set GB -> \bar R) (f : X -> R^o) (c : R^o -> R^o)
    (g : E -> E) (Dg : E -> Hom E E) :
  is_varifold V -> continuous (f : X -> RL) -> continuous c -> (forall s, `|c s| <= 1) ->
  is_first_variation_test_field setT g Dg ->
  exists F : R, is_measure_integral V (rt (fun z : GB => c (f z.1) * dvi Dg z)) F%:E.
Proof.
move=> varifold_V continuous_f continuous_c bound_c test_g.
have [measure_V radon_V] := varifold_V.
have K_dvi := first_variation_integrand_K k test_g.
have continuous_dvi : continuous (dvi Dg : GB -> R^o) := K_dvi.1.
have continuous_f' : continuous (f : X -> R^o) := continuous_f.
have continuous_cfpi : continuous (fun z : GB => c (f z.1) : R^o).
  move=> z; exact: (continuous_comp (@grassmann_bundle_point_continuous R n k z)
    (continuous_comp (continuous_f' z.1) (continuous_c (f z.1)))).
have continuous_cf : continuous (fun z : GB => c (f z.1) * dvi Dg z : R^o).
  by move=> z; apply: continuousM; [exact: continuous_cfpi | exact: continuous_dvi].
have measurable_cf := continuous_real_integrand_measurable measure_V
  (radon_borel_regular measure_V radon_V) continuous_cf.
have K_abs := slice_abs_K K_dvi.
have summable_abs : summable_real_functions V (fun z => `|dvi Dg z|).
  by exists (radon_value V (fun z => `|dvi Dg z|));
    exact: radon_value_integral measure_V radon_V _ K_abs.
have control (z : GB) : setT z ->
    (forall j : nat, `|c (f z.1) * dvi Dg z| <= `|dvi Dg z|) /\
    exists M, forall j, (M <= j)%N -> c (f z.1) * dvi Dg z = c (f z.1) * dvi Dg z.
  by move=> _; split; [move=> j; rewrite normrM ler_piMl ?normr_ge0 | exists 0%N].
have [a [b [_ integral _]]] := slice_dominated_limit measure_V summable_abs
  (fun _ => measurable_cf) (measure_almost_everywhere_true measure_V) control.
by exists b.
Qed.

(** Source for [slice_superlevel_identity]: Allard 4.10(1), pp. 441–442,
    with η representing δV on the test fields supported in spt g only; this
    form is used for varifolds in open sets. Supporting lemma. *)
Lemma slice_superlevel_identity (V : set GB -> \bar R) (eta : E -> E) (f : X -> R^o) (r : R)
    (g : E -> E) (Dg : E -> Hom E E) (O : set X) (Df : E -> Hom E R^o)
    (gradf : E -> E) :
  is_varifold V -> is_radon_measure (total_first_variation V) ->
  (forall g' Dg', is_first_variation_test_field setT g' Dg' -> spt g' `<=` spt g ->
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x => dot (g' x) (eta x))) (first_variation V Dg')%:E) ->
  continuous (f : X -> RL) -> is_first_variation_test_field setT g Dg -> open O ->
  spt_weight V `&` [set x | f x = r] `&` spt g `<=` O ->
  norm_class_all_orders hN hAbs O f ->
  (forall x, O x -> has_norm_differential N abs O f x (Df x)) ->
  (forall x, O x -> is_differential_gradient dot (Df x) (gradf x)) ->
  is_varifold (measure_restrict V [set z : GB | r < f z.1]) /\
  exists (a L d : R) (I : R -> R),
    [/\ is_measure_integral (total_first_variation V)
          (real_total_integrand (fun x : X =>
            (if r < f x then 1 else 0) * dot (g x) (eta x))) a%:E,
      0 < d,
      forall h, 0 < h < d ->
        is_measure_subset_integral V [set z : GB | r < f z.1 < r + h]
          (rt (fun z : GB => dot ((set_val z.2 : Hom E E) (g z.1)) (gradf z.1))) (I h)%:E,
      h^-1 * I h @[h --> 0^'+] --> L &
      a = first_variation (measure_restrict V [set z : GB | r < f z.1]) Dg + L].
Proof.
move=> varifold_V radon_var rep continuous_f test_g open_O level_O class_f diff_f grad_f.
have continuous_f' : continuous (f : X -> R^o) := continuous_f.
have [measure_V radon_V] := varifold_V.
have measure_var := total_first_variation_is_measure varifold_V.
pose A := [set z : GB | r < f z.1].
have continuous_fpi : continuous (fun z : GB => f z.1 : R^o).
  move=> z; exact: (continuous_comp (@grassmann_bundle_point_continuous R n k z)
    (continuous_f' z.1)).
have open_A : open A.
  by apply: open_comp (open_gt (y := r))=> z _; exact: continuous_fpi.
have varifold_A : is_varifold (measure_restrict V A).
  exact: slice_restrict_varifold varifold_V (open_borel_set open_A).
split=> //.
pose K := spt_weight V `&` spt g.
have compact_K : compact K.
  rewrite /K setIC; apply: compact_closedI; last exact: measure_support_closed.
  exact: test_field_support_compact test_g.
have level_K : K `&` [set x | f x = r] `<=` O.
  by move=> x [[spt_x g_x] level]; apply: level_O; split=> //; split.
have [d positive_d margin] := slice_margin compact_K open_O
  (fun x _ => continuous_f x) level_K.
pose K1 := K `&` (f @^-1` closed_ball_ Num.norm (r : R^o) d).
have compact_K1 : compact K1.
  apply: compact_closedI=> //; apply: preimage_closed; last exact: closed_closed_ball_.
  by move=> x _; exact: continuous_f'.
have K1_O : K1 `<=` O.
  move=> x [Kx close]; apply: margin; split=> //.
  have close' : `|r - f x| <= d := close.
  by rewrite /= distrC.
have [B positive_B bound_B] := slice_differential_bound compact_K1 K1_O class_f diff_f.
have margin_h h : 0 < h <= d ->
    spt_weight V `&` spt g `&` [set x | r <= f x <= r + h] `<=` K1.
  move=> /andP [positive_h small_h] x [[spt_x g_x] /andP [lo hi]].
  split; first by split.
  have close : `|r - f x| <= d by rewrite ler_norml; apply/andP; split; lra.
  exact: close.
have /choice [AF identity] : forall h : R, exists p : R * R, 0 < h <= d ->
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x : X => allard_slice_ramp r h (f x) * dot (g x) (eta x)))
      p.1%:E /\
    is_measure_integral V (rt (fun z : GB => allard_slice_ramp r h (f z.1) * dvi Dg z))
      p.2%:E /\
    is_measure_integral V (rt (fun z : GB => allard_slice_ramp_derivative r h (f z.1) *
      Df z.1 ((set_val z.2 : Hom E E) (g z.1)))) (p.1 - p.2)%:E.
  move=> h; case: (pselect (0 < h <= d))=> [range|outside]; last first.
    by exists (0, 0)=> range; case: outside.
  have /andP [positive_h small_h] := range.
  have margin_O := subset_trans (margin_h h range) K1_O.
  have bound_h x : (spt_weight V `&` spt g `&` [set x | r <= f x <= r + h]) x ->
      forall v, `|Df x v| <= B * N v.
    by move=> Kx; exact: bound_B (margin_h h range x Kx).
  have [a [integral_var integral_V]] := slice_ramp_identity varifold_V rep test_g
    continuous_f open_O class_f diff_f positive_h margin_O positive_B bound_h.
  have ramp_abs s : `|allard_slice_ramp r h s| <= 1.
    by have /andP [lo hi] := @slice_ramp_range r h s; rewrite ger0_norm.
  have [F integral_F] := slice_lift_integral varifold_V continuous_f
    (@slice_ramp_continuous r h) ramp_abs test_g.
  exists (a, F)=> _; split=> //; split=> //=.
  have difference := real_total_integral_subtract measure_V integral_V integral_F.
  suff -> : (fun z : GB => allard_slice_ramp_derivative r h (f z.1) *
      Df z.1 ((set_val z.2 : Hom E E) (g z.1))) =
    (fun z : GB => allard_slice_ramp r h (f z.1) * dvi Dg z +
      allard_slice_ramp_derivative r h (f z.1) * Df z.1 ((set_val z.2 : Hom E E) (g z.1)) -
      allard_slice_ramp r h (f z.1) * dvi Dg z) by [].
  by apply: funext=> z; rewrite addrAC subrr add0r.
pose I h := h * ((AF h).1 - (AF h).2).
have integral_I h : 0 < h < d ->
    is_measure_subset_integral V [set z : GB | r < f z.1 < r + h]
      (rt (fun z : GB => dot ((set_val z.2 : Hom E E) (g z.1)) (gradf z.1))) (I h)%:E.
  move=> /andP [positive_h small_h].
  have range : 0 < h <= d by rewrite positive_h ltW.
  have scaled := real_total_integral_scale measure_V h (identity h range).2.2.
  pose T (z : GB) := if r < f z.1 < r + h
    then dot ((set_val z.2 : Hom E E) (g z.1)) (gradf z.1) else 0.
  have on z : [set z : GB | r < f z.1 < r + h] z ->
      T z = dot ((set_val z.2 : Hom E E) (g z.1)) (gradf z.1).
    by move=> inside; rewrite /T inside.
  have off z : ~ [set z : GB | r < f z.1 < r + h] z -> T z = 0.
    by move=> outside; rewrite /T ifN //; apply/negP.
  apply: (real_subset_integral_total V _ on off).2.
  apply: (slice_almost_integral measure_V (varifold_support_almost_everywhere varifold_V)
    _ scaled).
  move=> z spt_z; rewrite /T /allard_slice_ramp_derivative.
  case: ifP=> inside; last by rewrite mul0r mulr0.
  rewrite mulrA mulfV ?gt_eqF // mul1r.
  case: (pselect (g z.1 = 0))=> [g0|g_nonzero].
    by rewrite g0 !linear0 (bil0l (inner_bilinear P)).
  have K1_z : K1 z.1.
    apply: (margin_h h range); split; first by split=> //; exact: subset_closure.
    by move/andP: inside=> [lo hi]; apply/andP; split; exact: ltW.
  exact: grad_f (K1_O _ K1_z) _.
pose chi (s : R) : R := if r < s then 1 else 0.
have summable_eta : summable_real_functions (total_first_variation V)
    (fun x : X => `|dot (g x) (eta x)|).
  apply: (summable_real_absolute measure_var).
  by exists (first_variation V Dg); exact: rep _ _ test_g (fun x hx => hx).
have K_dvi := first_variation_integrand_K k test_g.
have summable_dvi : summable_real_functions V (fun z => `|dvi Dg z|).
  by exists (radon_value V (fun z => `|dvi Dg z|));
    exact: radon_value_integral measure_V radon_V _ (slice_abs_K K_dvi).
have ramp_chi (u : nat -> R) (s : R) : (forall m, 0 < u m) ->
    (forall c, 0 < c -> exists M, forall m, (M <= m)%N -> u m < c) ->
    exists M, forall m, (M <= m)%N -> allard_slice_ramp r (u m) s = chi s.
  move=> positive_u small_u; rewrite /chi; case: ltrP=> [above|below].
    have positive_sr : 0 < s - r by rewrite subr_gt0.
    have [M small] := small_u (s - r) positive_sr.
    exists M=> m Mm; apply: slice_ramp_high=> //.
    by have := small m Mm; lra.
  by exists 0%N=> m _; exact: slice_ramp_low.
have limits (u : nat -> R) : (forall m, 0 < u m <= d) ->
    (forall c, 0 < c -> exists M, forall m, (M <= m)%N -> u m < c) ->
    exists a b : R,
      [/\ is_measure_integral (total_first_variation V)
          (real_total_integrand (fun x : X => chi (f x) * dot (g x) (eta x))) a%:E,
        is_measure_integral V (rt (fun z : GB => chi (f z.1) * dvi Dg z)) b%:E,
        extended_order_limit (fun m => (AF (u m)).1%:E) a%:E &
        extended_order_limit (fun m => (AF (u m)).2%:E) b%:E].
  move=> range_u small_u.
  have positive_u m : 0 < u m by have /andP [] := range_u m.
  have ramp_bound m s : `|allard_slice_ramp r (u m) s| <= 1.
    by have /andP [lo hi] := @slice_ramp_range r (u m) s; rewrite ger0_norm.
  have control1 (x : X) : setT x ->
      (forall m, `|allard_slice_ramp r (u m) (f x) * dot (g x) (eta x)| <=
        `|dot (g x) (eta x)|) /\
      exists M, forall m, (M <= m)%N -> allard_slice_ramp r (u m) (f x) * dot (g x) (eta x) =
        chi (f x) * dot (g x) (eta x).
    move=> _; split; first by move=> m; rewrite normrM ler_piMl ?normr_ge0.
    have [M equal] := ramp_chi u (f x) positive_u small_u.
    by exists M=> m Mm; rewrite equal.
  have [a1 [a [integral1 integral_a limit_a]]] := slice_dominated_limit measure_var
    summable_eta (fun m => (identity (u m) (range_u m)).1.1)
    (measure_almost_everywhere_true measure_var) control1.
  have control2 (z : GB) : setT z ->
      (forall m, `|allard_slice_ramp r (u m) (f z.1) * dvi Dg z| <= `|dvi Dg z|) /\
      exists M, forall m, (M <= m)%N -> allard_slice_ramp r (u m) (f z.1) * dvi Dg z =
        chi (f z.1) * dvi Dg z.
    move=> _; split; first by move=> m; rewrite normrM ler_piMl ?normr_ge0.
    have [M equal] := ramp_chi u (f z.1) positive_u small_u.
    by exists M=> m Mm; rewrite equal.
  have [b1 [b [integral2 integral_b limit_b]]] := slice_dominated_limit measure_V
    summable_dvi (fun m => (identity (u m) (range_u m)).2.1.1)
    (measure_almost_everywhere_true measure_V) control2.
  have a1E : a1 = fun m => (AF (u m)).1.
    apply: funext=> m; apply: EFin_inj.
    exact: measure_integral_unique (integral1 m) (identity (u m) (range_u m)).1.
  have b1E : b1 = fun m => (AF (u m)).2.
    apply: funext=> m; apply: EFin_inj.
    exact: measure_integral_unique (integral2 m) (identity (u m) (range_u m)).2.1.
  rewrite a1E in limit_a; rewrite b1E in limit_b.
  by exists a, b; split.
pose u0 (m : nat) := d / m.+1%:R.
have range_u0 m : 0 < u0 m <= d.
  apply/andP; split; first by rewrite /u0 divr_gt0 // ltr0n.
  rewrite /u0 ler_pdivrMr ?ltr0n //; apply: ler_peMr; first exact: ltW.
  by rewrite ler1n.
have small_u0 c : 0 < c -> exists M, forall m, (M <= m)%N -> u0 m < c.
  move=> positive_c.
  have [M large] : exists M : nat, d / c < M%:R.
    by exists (Num.truncn (d / c)).+1; exact: truncnS_gt.
  exists M=> m Mm.
  have bigger : d / c < m.+1%:R.
    by apply: (lt_le_trans large); rewrite ler_nat; exact: leqW.
  rewrite ltr_pdivrMr // in bigger.
  by rewrite /u0 ltr_pdivrMr ?ltr0n // mulrC.
have [a [b [integral_a integral_b _ _]]] := limits u0 range_u0 small_u0.
have b_first : b = first_variation (measure_restrict V A) Dg.
  have [measure_VA radon_VA] := varifold_A.
  have integral_A : is_measure_integral (measure_restrict V A) (rt (dvi Dg))
      (radon_value (measure_restrict V A) (dvi Dg))%:E.
    exact: radon_value_integral measure_VA radon_VA _ K_dvi.
  have measurable_A : measure_measurable V A := radon_open_measurable radon_V open_A.
  have zero_extension := (@restricted_integral_zero_extension_iff R GB V measure_V A _ _
    measurable_A).1 integral_A.
  have on z : A z -> chi (f z.1) * dvi Dg z = dvi Dg z.
    by move=> Az; rewrite /chi Az mul1r.
  have off z : ~ A z -> chi (f z.1) * dvi Dg z = 0.
    by move=> notAz; rewrite /chi ifN ?mul0r //; apply/negP.
  have total := (real_subset_integral_total V _ on off).1 zero_extension.
  by apply: EFin_inj; exact: measure_integral_unique integral_b total.
exists a, (a - b), d, I; split.
- exact: integral_a.
- exact: positive_d.
- by move=> h range; exact: integral_I.
- apply/cvg_at_rightP=> u [positive_u cvg_u].
  have small_u c : 0 < c -> exists M, forall m, (M <= m)%N -> u m < c.
    move=> positive_c; have := cvg_u; move/cvgr_lt=> /(_ c positive_c) [M _ eventually].
    by exists M=> m Mm; exact: eventually.
  pose w m := Num.min (u m) (d / 2).
  have range_w m : 0 < w m <= d.
    rewrite /w lt_min positive_u divr_gt0 //=.
    by rewrite ge_min; apply/orP; right; rewrite ler_pdivrMr //; lra.
  have small_w c : 0 < c -> exists M, forall m, (M <= m)%N -> w m < c.
    move=> positive_c; have [M small] := small_u c positive_c.
    by exists M=> m Mm; rewrite /w gt_min small.
  have [a' [b' [integral_a' integral_b' limit_a limit_b]]] := limits w range_w small_w.
  have a'_a : a' = a by apply: EFin_inj; exact: measure_integral_unique integral_a' integral_a.
  have b'_b : b' = b by apply: EFin_inj; exact: measure_integral_unique integral_b' integral_b.
  rewrite a'_a in limit_a; rewrite b'_b in limit_b.
  apply/(@cvgrPdist_lt _ R^o)=> eps positive_eps.
  have positive_half : 0 < eps / 2 by rewrite divr_gt0.
  have [M1 close1] := extended_finite_order_limit_error limit_a positive_half.
  have [M2 close2] := extended_finite_order_limit_error limit_b positive_half.
  have positive_d2 : 0 < d / 2 by rewrite divr_gt0.
  have [M3 small3] := small_u (d / 2) positive_d2.
  exists (maxn M1 (maxn M2 M3))=> // m /=.
  rewrite !geq_max=> /and3P [M1m M2m M3m].
  have u_small := small3 m M3m.
  have w_u : w m = u m by rewrite /w min_l // ltW.
  have positive_um := positive_u m.
  rewrite /I mulKf ?gt_eqF // -w_u.
  have e1 := close1 m M1m; have e2 := close2 m M2m.
  move: e1 e2; rewrite !ltr_norml=> /andP [e1 e1'] /andP [e2 e2'].
  by apply/andP; split; lra.
- by rewrite -b_first addrC subrK.
Qed.

(** Source for [allard_4_10_1]: Allard 4.10(1), pp. 441–442; blueprint
    al:4.10(1), for W = R^n. Suppose V ∈ V_k(R^n), ‖δV‖ is a Radon
    measure, r ∈ R, f : R^n → R is continuous, g ∈ X(R^n), and f is smooth
    on an open set O containing spt ‖V‖ ∩ {x : f(x) = r} ∩ spt g, with
    differential Df and gradient grad f on O. Let χ be the characteristic
    function of {x : r < f(x)}. Then V ⌞ {(x, S) : r < f(x)} is a
    varifold, the limit below exists, and
      δV(χ g) = δ(V ⌞ {(x, S) : r < f(x)})(g)
        + lim_{h → 0+} h^{-1} ∫_{{(x, S) : r < f(x) < r + h}}
            S(g(x)) • grad f(x) dV(x, S),
    where δV(χ g) = ∫ χ(x) g(x) • η(V; x) d‖δV‖ x as in 4.3(2); η is any
    function with the property 4.3(2). The integrals over
    {(x, S) : r < f(x) < r + h} exist for 0 < h < d. Direct
    formalisation. *)
Theorem allard_4_10_1 (V : set GB -> \bar R) (eta : E -> E) (f : X -> R^o) (r : R)
    (g : E -> E) (Dg : E -> Hom E E) (O : set X) (Df : E -> Hom E R^o)
    (gradf : E -> E) :
  is_varifold V -> is_radon_measure (total_first_variation V) ->
  (forall g' Dg', is_first_variation_test_field setT g' Dg' ->
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x => dot (g' x) (eta x))) (first_variation V Dg')%:E) ->
  continuous (f : X -> RL) -> is_first_variation_test_field setT g Dg -> open O ->
  spt_weight V `&` [set x | f x = r] `&` spt g `<=` O ->
  norm_class_all_orders hN hAbs O f ->
  (forall x, O x -> has_norm_differential N abs O f x (Df x)) ->
  (forall x, O x -> is_differential_gradient dot (Df x) (gradf x)) ->
  is_varifold (measure_restrict V [set z : GB | r < f z.1]) /\
  exists (a L d : R) (I : R -> R),
    [/\ is_measure_integral (total_first_variation V)
          (real_total_integrand (fun x : X =>
            (if r < f x then 1 else 0) * dot (g x) (eta x))) a%:E,
      0 < d,
      forall h, 0 < h < d ->
        is_measure_subset_integral V [set z : GB | r < f z.1 < r + h]
          (rt (fun z : GB => dot ((set_val z.2 : Hom E E) (g z.1)) (gradf z.1))) (I h)%:E,
      h^-1 * I h @[h --> 0^'+] --> L &
      a = first_variation (measure_restrict V [set z : GB | r < f z.1]) Dg + L].
Proof.
move=> varifold_V radon_var rep.
apply: (slice_superlevel_identity varifold_V radon_var)=> g' Dg' test_g' _.
exact: rep.
Qed.

End SuperlevelVariation.
