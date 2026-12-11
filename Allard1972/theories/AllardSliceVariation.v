(** Allard (1972), 4.10(2), pp. 441–442; blueprint al:4.10(2)
    (sections2to5.tex). The principal result [allard_4_10_2] proves
    [allard_4_10_2_statement] of AllardSliceVariationStatement.v, whose
    statement is unchanged.

    The proof is carried out for each compact set C ⊆ W and then for W
    through an exhaustion by compact sets. For C, a varifold W' of R^n
    agreeing with V near C is supplied by [allard_radial_local_varifold],
    and η by 4.3(2) for W'. The identity of 4.10(1), localised to C, is
    [slice_localised_identity]; it repeats the proof of
    [allard_4_10_1_open] with the η of W'. As in the blueprint,
    |S(g(x)) • grad f(x)| ≤ |g(x)| |S(grad f(x))| bounds the limit term,
    and outer regularity of ‖δV‖ and ‖V‖ passes from open to Borel sets.

    Divergences of the proof route.
    1. The blueprint differentiates the nondecreasing family of measures
       μ_r(A) = ∫_{π^{-1}[A] ∩ {a < f ≤ r}} |S(grad f(x))| dV(x, S) by
       2.6(3), bounds ‖δ(V ⌞ {r < f})‖ by ‖δV‖ ⌞ {r < f} + μ'(r), and
       integrates μ'(r)(φ) with Federer 2.9.19 and 2.9.20. Here μ'(r)(G)
       is replaced, for each open set G ⊆ int C, by the lower right
       derivate liminf_{h → 0+} h^{-1} μ(π^{-1}[G] ∩ {r < f < r + h}) of
       the distribution function of μ ⌞ π^{-1}[G]; its integral over
       ]a, b[ is bounded by μ(π^{-1}[G] ∩ {a < f < b}) through the
       interval estimate of Federer 4.2.1, which rests on 2.9.19. Open
       sets G take the place of the test functions φ, and 2.6(3) is not
       used.
    2. The bands {a < f < r} are used for all r < b, the smoothness of f
       being assumed near spt ‖V‖ ∩ {a ≤ f ≤ b}; the limit b' → b− of the
       blueprint is not needed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions cardinality reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm HilbertFormCompactness Hom RealNormUP RealMetricBackground MetricSubsetBackground
  NormDifferentialUP NormDifferentialLocal NormRegularity NormRegularityOperations
  DifferentialGradientUP MeasureUP MeasureBasic MeasureSplit MeasureSupport
  MeasureRestriction MeasureRestrictionSupport MeasurePushforward PushforwardMeasurableSets
  MeasureIntegralUP MeasureSubsetIntegral RealSubsetIntegralGraph TopologicalBorel
  BorelRegularMeasureUP RadonMeasureUP RadonBorelRegularity ExtendedRealBoundsUP
  MeasureFamilySupremum MeasureFamilySupremumUP PartialFunctionUP Bilinear InnerProductUP
  SummableRealFunctionUP FiniteCoordinates NormOpenDomainLaws SmoothCompactSet
  SmoothCompactExhaustionUP SmoothCompactExhaustionExistence
  EuclideanDistributionMeasureContext NormMetric MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionBasic PartialZeroExtension PartialExtendedArithmetic ExtendedRealPartial
  PartialExtendedOrderLoci MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureUpperIntegralMonotone MeasureUpperIntegralNonnegative MeasureUpperIntegralSubadditive
  MeasureBoundGraphEquivalence MeasureSubsetConstantIntegral ExtendedRealOrderTopology
  SubsetAbsoluteIntegral SubsetIntegralUpperConstant PartialAbsolutePartsGraph
  PositiveRadiusLimits PositiveRadiusLowerApproximation PositiveRadiusLimitBounds
  InnerNormInequalities MeasureDensity LebesgueScalarMeasure RadonSupport
  StieltjesDistributionFunction RealCurveDerivativeUP PositiveRadiusUnboundedValues
  ExtendedRealOrderLimit MeasureFiniteClosure MeasurableFunctionUP PartialFunctionPreimages
  FunctionLatticeUP MeasureIntegralGraphEquivalence MeasureUpperIntegralScale
  MeasureNonnegativeIntegral MeasureNonnegativeSubsetBound MeasureIntegralComparison
  MeasureSubsetIntegralScale RealTotalCharacteristicBounds StieltjesDistributionImage
  StieltjesImageMeasures StieltjesInducedPairLaws MeasureDerivationContext
  StieltjesDerivationClass RealCurveDerivativeIntegrands CurveArcLength StieltjesMonotone
  MonotoneStieltjesDifferentiation RealBVDerivativeIntegral AbsoluteContinuousPart
  AbsoluteContinuousPartBasic EuclideanLebesgueBoxes RadonBorelRegularity
  ContinuousBorelPreimages IncreasingUpperIntegralBound.
From Federer Require Import CurrentSliceMonotoneIntegral.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures
  AllardOrthogonalProjectors AllardFirstVariationSupportAgreement AllardFirstVariationRepresentation
  AllardFirstVariation AllardFirstVariationFunctional AllardFirstVariationLocality
  AllardLocalVarifolds AllardLocalFirstVariation AllardLocalVarifoldRestriction
  AllardLocalIntegralAgreement AllardRadialSmoothLocalisation AllardRadialLocalVarifold
  AllardZeroSetTangencyOpen AllardSliceVariationStatement AllardSuperlevelVariation
  AllardSuperlevelVariationOpen.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceMeasureTools.
Variable R : realType.
Variable T : choiceType.
Variable mu : set T -> \bar R.
Hypothesis measure_mu : is_measure mu.
Local Notation total := partial_function_total.
Local Notation msui := measure_subset_upper_integral.

(** Source for [slice_integral_upper]: Federer 2.4.2, p. 81: the upper
    integral of an integrable function is its integral. Supporting
    lemma. *)
Lemma slice_integral_upper (f : partial_function T (extended_real_line R)) a :
  is_measure_integral mu f a -> measure_upper_integral mu f = a.
Proof.
move=> hf.
exact: (measure_upper_integral_unique (measure_upper_integral_specification mu f) hf.2.1).
Qed.

(** Source for [slice_zero_extension_total]: Federer 2.4.10, p. 85: the
    zero extension f_A of a total function. Supporting lemma. *)
Lemma slice_zero_extension_total (A : set T) (F : T -> \bar R) x y :
  partial_function_graph (partial_function_zero_extension 0%E A (total F)) x y <->
  y = if `[< A x >] then F x else 0%E.
Proof.
rewrite partial_function_zero_extension_graph.
case: (pselect (A x))=> Ax.
- rewrite asboolT //; split; first by case=> [[_ <-]|[]].
  by move=> ->; left.
- rewrite asboolF //; split; first by case=> [[]|[_ ->]].
  by move=> ->; right.
Qed.

(** Source for [slice_subset_upper_le]: Federer 2.4.3(3), p. 82: the
    upper integral over A is monotone with respect to almost everywhere
    inequality on A. Supporting lemma. *)
Lemma slice_subset_upper_le (A : set T) (F G : T -> \bar R) :
  measure_almost_everywhere mu [set x | A x -> (F x <= G x)%E] ->
  (msui mu A (total F) <= msui mu A (total G))%E.
Proof.
move=> hFG; apply: (measure_upper_integral_monotone measure_mu).
apply: (measure_almost_everywhere_mono measure_mu _ hFG)=> x hx.
exists (if `[< A x >] then F x else 0%E), (if `[< A x >] then G x else 0%E).
split; first exact/slice_zero_extension_total.
split; first exact/slice_zero_extension_total.
by case: (pselect (A x))=> Ax; [rewrite !asboolT //; exact: hx | rewrite !asboolF].
Qed.

(** Source for [slice_subset_upper_ge0]: Federer 2.4.3(3), p. 82: the
    upper integral of a nonnegative function is nonnegative. Supporting
    lemma. *)
Lemma slice_subset_upper_ge0 (A : set T) (F : T -> \bar R) :
  (forall x, 0 <= F x)%E -> (0 <= msui mu A (total F))%E.
Proof.
move=> F0; apply: (measure_upper_integral_nonnegative measure_mu).
apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu)).
move=> x _; exists (if `[< A x >] then F x else 0%E); split.
  exact/slice_zero_extension_total.
by case: asboolP.
Qed.

(** Source for [slice_subset_upper_add]: Federer 2.4.3(6), p. 82: the
    upper integral of a sum of two nonnegative functions is at most the
    sum of their upper integrals. Supporting lemma. *)
Lemma slice_subset_upper_add (A : set T) (F G : T -> \bar R) :
  (forall x, 0 <= F x)%E -> (forall x, 0 <= G x)%E ->
  (msui mu A (total (fun x => F x + G x)) <= msui mu A (total F) + msui mu A (total G))%E.
Proof.
move=> F0 G0.
have u0 := slice_subset_upper_ge0 A F0.
have v0 := slice_subset_upper_ge0 A G0.
have [infinite|finite] := eqVneq (msui mu A (total F) + msui mu A (total G))%E +oo%E.
  by rewrite infinite leey.
have hz : extended_add (msui mu A (total F)) (msui mu A (total G)) =
    Some (msui mu A (total F) + msui mu A (total G))%E.
  by rewrite /extended_add ge0_adde_def.
have := measure_upper_integral_subadditive measure_mu hz.
rewrite ltey => /(_ finite); apply: le_trans; rewrite le_eqVlt; apply/orP; left; apply/eqP.
apply: measure_upper_integral_graph_equivalent=> x y.
rewrite slice_zero_extension_total partial_extended_function_add_graph.
split.
- move=> ->; exists (if `[< A x >] then F x else 0%E), (if `[< A x >] then G x else 0%E).
  split; first exact/slice_zero_extension_total.
  split; first exact/slice_zero_extension_total.
  case: (pselect (A x))=> Ax.
    by rewrite !asboolT // /extended_add ge0_adde_def ?inE.
  by rewrite !asboolF // /extended_add ge0_adde_def ?inE // add0e.
- move=> [c [d [/slice_zero_extension_total -> [/slice_zero_extension_total -> sum]]]].
  case: (pselect (A x)) sum=> Ax.
    by rewrite !asboolT // /extended_add ge0_adde_def ?inE // => -[].
  by rewrite !asboolF // /extended_add ge0_adde_def ?inE // add0e => -[].
Qed.

(** Source for [slice_subset_constant]: Federer 2.4.10, p. 85, and
    2.4.5, p. 83: the upper integral over a measurable set A of a
    nonnegative constant c is c mu(A). Supporting lemma. *)
Lemma slice_subset_constant (A : set T) (c : \bar R) :
  measure_measurable mu A -> (0 <= c)%E ->
  msui mu A (total (fun _ => c)) = (c * mu A)%E.
Proof.
move=> measurable_A c0.
exact: slice_integral_upper
  (measure_nonnegative_constant_subset_integral measure_mu measurable_A c0).
Qed.

(** Source for [slice_subset_real]: Federer 2.4.10, p. 85: the upper
    integral over A of a real function, as a total extended-real
    function. Supporting lemma. *)
Lemma slice_subset_real (A : set T) (F : T -> R) :
  msui mu A (real_total_integrand F) = msui mu A (total (fun x => (F x)%:E)).
Proof.
apply: measure_upper_integral_graph_equivalent=> x y.
rewrite slice_zero_extension_total partial_function_zero_extension_graph
  real_total_integrand_graph.
case: (pselect (A x))=> Ax; [rewrite asboolT // | rewrite asboolF //].
- by split; [case=> [[_ <-]|[]] | move=> ->; left].
- by split; [case=> [[]|[_ ->]] | move=> ->; right].
Qed.

(** Source for [slice_density_bound]: Federer 2.4.10, p. 85: if
    0 ≤ psi ≤ c almost everywhere on a measurable set A, then
    ∫_A psi dmu ≤ c mu(A). Supporting lemma. *)
Lemma slice_density_bound (A : set T) (psi : T -> R) (c : R) :
  measure_measurable mu A -> 0 <= c ->
  measure_almost_everywhere mu [set x | A x -> psi x <= c] ->
  (msui mu A (real_total_integrand psi) <= c%:E * mu A)%E.
Proof.
move=> measurable_A c0 bound.
rewrite slice_subset_real -slice_subset_constant ?lee_fin //.
apply: slice_subset_upper_le; apply: (measure_almost_everywhere_mono measure_mu _ bound).
by move=> x hx Ax; rewrite lee_fin; exact: hx.
Qed.

(** Source for [slice_subset_upper_le2]: Federer 2.4.3(3), p. 82, for
    zero extensions f_A and g_B of total functions: if f_A ≤ g_B almost
    everywhere, then ∫^*_A f ≤ ∫^*_B g. Supporting lemma. *)
Lemma slice_subset_upper_le2 (A B : set T) (F G : T -> \bar R) :
  measure_almost_everywhere mu
    [set x | ((if `[< A x >] then F x else 0) <= if `[< B x >] then G x else 0)%E] ->
  (msui mu A (total F) <= msui mu B (total G))%E.
Proof.
move=> hFG; apply: (measure_upper_integral_monotone measure_mu).
apply: (measure_almost_everywhere_mono measure_mu _ hFG)=> x hx.
exists (if `[< A x >] then F x else 0%E), (if `[< B x >] then G x else 0%E).
split; first exact/slice_zero_extension_total.
by split; first exact/slice_zero_extension_total.
Qed.

(** Source for [slice_subset_abs]: Federer 2.4.4(7), p. 82: the upper
    integral over A of |f| for a real function f. Supporting lemma. *)
Lemma slice_subset_abs (A : set T) (F : T -> R) :
  msui mu A (partial_extended_function_absolute_value (real_total_integrand F)) =
    msui mu A (total (fun x => (`|F x|)%:E)).
Proof.
apply: measure_upper_integral_graph_equivalent=> x y.
rewrite slice_zero_extension_total partial_function_zero_extension_graph.
case: (pselect (A x))=> Ax; [rewrite asboolT // | rewrite asboolF //].
- split; first by case=> [[_ [c [/real_total_integrand_graph <- <-]]]|[]].
  by move=> ->; left; split=> //; exists (F x)%:E; split=> //; exact/real_total_integrand_graph.
- by split; [case=> [[]|[_ ->]] | move=> ->; right].
Qed.

(** Source for [slice_integral_abs_bound]: Federer 2.4.4(7), p. 82, and
    2.4.10, p. 85: if f vanishes off a measurable set A and |f| ≤ c on A,
    then |∫ f dmu| ≤ c mu(A). Supporting lemma. *)
Lemma slice_integral_abs_bound (A : set T) (F : T -> R) (c z : R) :
  measure_measurable mu A -> 0 < c -> (forall x, ~ A x -> F x = 0) ->
  (forall x, A x -> `|F x| <= c) ->
  is_measure_integral mu (real_total_integrand F) z%:E -> (`|z|%:E <= c%:E * mu A)%E.
Proof.
move=> measurable_A c0 off bound hI.
have hS : is_measure_subset_integral mu A (real_total_integrand F) z%:E.
  by apply/(real_subset_integral_total mu (f := F) (g := F)).
have [J [hJ hzJ]] := subset_integral_absolute_bound measure_mu hS.
apply: le_trans hzJ _.
apply: (subset_integral_positive_constant_upper_bound measure_mu measurable_A c0 _ hJ).
move=> x j Ax [y [/real_total_integrand_graph <- <-]].
by rewrite abse_EFin lee_fin; exact: bound.
Qed.

(** Source for [slice_subset_total]: Federer 2.4.10, p. 85: the upper
    integral over A of a total function F is the upper integral of the
    function equal to F on A and to 0 elsewhere. Supporting lemma. *)
Lemma slice_subset_total (A : set T) (F : T -> \bar R) :
  msui mu A (total F) =
    measure_upper_integral mu (total (fun x => if `[< A x >] then F x else 0%E)).
Proof.
apply: measure_upper_integral_graph_equivalent=> x y.
by rewrite slice_zero_extension_total; split=> [->|<-].
Qed.

End SliceMeasureTools.

Section SliceRightLimits.
Variable R : realType.

(** Source for [slice_right_near]: a property holding for all h near 0
    from the right holds on an interval 0 < h < d. Supporting lemma. *)
Lemma slice_right_near (Q : R -> Prop) :
  (\forall h \near 0^'+, Q h) -> exists2 d : R, 0 < d & forall h, 0 < h < d -> Q h.
Proof.
move=> /nbhs_ballP [d d0 hd]; exists d=> // h /andP [h0 hd'].
apply: hd; last exact: h0.
by rewrite /ball /= sub0r normrN gtr0_norm.
Qed.

(** Source for [slice_limit_liminf]: Federer 2.10.19, p. 181: if
    q(h) → l as h → 0+ and |q(h)| ≤ Q(h) for 0 < h < d, then
    |l| ≤ liminf_{h → 0+} Q(h). Supporting lemma. *)
Lemma slice_limit_liminf (q : R -> R) (Q : R -> \bar R) (l d : R) :
  q h @[h --> 0^'+] --> l -> 0 < d -> (forall h, 0 < h < d -> (`|q h|%:E <= Q h)%E) ->
  (`|l|%:E <= positive_radius_lower_limit Q)%E.
Proof.
move=> lim_q d0 bound.
apply/lee_addgt0Pr=> e e0.
have near_l : (q : R -> R^o) h @[h --> 0^'+] --> (l : R^o) := lim_q.
move/cvgrPdist_lt: near_l=> /(_ e e0) near_l.
have [d' d'0 close] := slice_right_near near_l.
have m0 : 0 < Num.min d d' by rewrite lt_min d0 d'0.
have low : ((`|l| - e)%:E <= positive_radius_lower_limit Q)%E.
  apply: (positive_radius_lower_eventual_bound m0)=> h /andP [h0 hm].
  have hd : 0 < h < d by rewrite h0 (lt_le_trans hm) // ge_min lexx.
  have hd' : 0 < h < d' by rewrite h0 (lt_le_trans hm) // ge_min lexx orbT.
  apply: le_trans (bound h hd); rewrite lee_fin.
  have := close h hd'; have := ler_dist_dist l (q h).
  move=> h1 h2; have := lerB_dist l (q h); lra.
by rewrite -[`|l|](subrK e) EFinD; exact: leeD2r.
Qed.

(** Source for [slice_epsilon_split]: the arithmetic of the choice of
    ε_1 = ε / (2 (b − a)) and ε_2 = ε / (2 (M + 1)). Supporting lemma. *)
Lemma slice_epsilon_split (e e1 e2 l M : R) : 0 <= e2 -> 0 <= M ->
  e1 * l = e / 2 -> e2 * (M + 1) = e / 2 -> e1 * l + M * e2 <= e.
Proof. by move=> e20 M0 h1 h2; nra. Qed.

End SliceRightLimits.

(** Source for [slice_radon_outer]: Federer 2.2.5, p. 62 (outer
    regularity of Radon measures): if B is measurable with mu(B) < ∞ and
    e > 0, then B ⊆ G and mu(G ∖ B) ≤ e for some open set G. Supporting
    lemma. *)
Lemma slice_radon_outer (R : realType) (T : topologicalType) (mu : set T -> \bar R)
    (B : set T) (e : R) :
  is_measure mu -> is_radon_measure mu -> measure_measurable mu B -> (mu B < +oo)%E ->
  0 < e -> exists G, [/\ open G, B `<=` G & (mu (G `\` B) <= e%:E)%E].
Proof.
move=> measure_mu radon_mu measurable_B finite_B positive_e.
apply: contrapT=> none.
have big : (mu B + e%:E <= mu B)%E.
  apply: (radon_outer_greatest radon_mu)=> G open_G B_G.
  rewrite (measurable_B G) (_ : G `&` B = B); last exact/setIidr.
  apply: leeD2l; rewrite leNgt; apply/negP=> small.
  by apply: none; exists G; split=> //; exact: ltW.
have fin : mu B \is a fin_num by rewrite ge0_fin_numE ?measure_nonnegative.
move: big; rewrite -[X in (_ <= X)%E]adde0 leeD2lE // lee_fin leNgt.
by rewrite positive_e.
Qed.

Section SliceVariation.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation F := (real_norm_metric_space hN).
Local Notation hAbs := (scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation S := (real_line_metric R).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation rt := real_total_integrand.
Local Notation msui := measure_subset_upper_integral.
Local Notation total := partial_function_total.
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation spt g := (closure [set y : X | g y <> 0]).
Variable W : set X.
Local Notation GW := (@metric_subset R GB (pi @^-1` W)).
Local Notation ambient V := (@allard_local_to_ambient R n k W V).
Local Notation variation V := (@allard_local_total_first_variation R n k W V).
Local Notation cut V C := (@allard_local_base_cut R n k W V C).

(** Source for [slice_compact_exhaustion]: Federer 4.1.1, p. 344, the
    exhaustion of an open subset W of R^n by compact sets K_1 ⊆ K_2 ⊆ …
    such that every compact subset of W lies in the interior of some K_j.
    Supporting lemma. *)
Lemma slice_compact_exhaustion : open W ->
  exists Cs : nat -> set X, [/\ forall j, compact (Cs j) /\ Cs j `<=` W,
    forall i j, (i <= j)%N -> Cs i `<=` Cs j &
    forall D, compact D -> D `<=` W -> exists j, D `<=` interior (Cs j)].
Proof.
move=> open_W.
have norm_to_inner := @euclidean_distribution_norm_to_inner R n.
have inner_to_norm := @euclidean_distribution_inner_to_norm R n.
have interior_W x : W x -> norm_domain_interior N W x.
  by move=> Wx; exact: open_norm_domain_interior open_W Wx.
have [K hK] := @smooth_compact_exhaustion_exists R E N hN n (@coordinate_basis R n)
  (@coordinate_basisP R n) W interior_W.
exists (fun j => smooth_compact_carrier (K j)); split.
- move=> j; split; last exact: smooth_compact_in_domain.
  have h := continuous_compact (continuous_subspaceT norm_to_inner)
    (smooth_compact_is_compact (K j)).
  by rewrite image_id in h.
- by move=> i j hij; exact: smooth_compact_exhaustion_monotone hK i j hij.
- move=> D compact_D D_W.
  have compact_F : @compact F D.
    have h := continuous_compact (continuous_subspaceT inner_to_norm) compact_D.
    by rewrite image_id in h.
  pose D0 := @Build_smooth_compact_set R E N hN W D D_W compact_F.
  have [j [G [open_G [D_G G_K]]]] := smooth_compact_exhaustion_neighbourhood hK D0.
  have open_GX : open (G : set X).
    exact: (continuousP (fun x : X => (x : F))).1 inner_to_norm G open_G.
  exists j=> x Dx.
  exact: (filterS G_K (open_nbhs_nbhs (conj open_GX (D_G x Dx)))).
Qed.

(** Source for [slice_localised_identity]: Allard 4.10(1), pp. 441–442,
    blueprint al:4.10(1), for a varifold V in an open set W, as in the
    proof of [allard_4_10_1_open]: a varifold W' in R^n equal to V over an
    open set H with C ⊆ H ⊆ W, with ‖δW'‖ a Radon measure represented by
    η as in 4.3(2), yields the identity of 4.10(1) with δV(χ g) computed
    as ∫ χ(x) g(x) • η(x) d‖δW'‖ x. Supporting lemma (the localisation step
    of [allard_4_10_1_open], with the representation for W'). *)
Lemma slice_localised_identity (V : set GW -> \bar R) (W' : set GB -> \bar R) (H : set X)
    (eta : E -> E) (f : X -> R^o) (r : R) (g : E -> E) (Dg : E -> Hom E E) (C O : set X)
    (Df : E -> Hom E R^o) (gradf : E -> E) :
  open W -> @allard_local_varifold R n k W V ->
  is_varifold W' -> is_radon_measure (total_first_variation W') ->
  open H -> C `<=` H -> H `<=` W ->
  (forall A : set GB, A `<=` pi @^-1` H -> W' A = ambient V A) ->
  (forall A : set X, A `<=` H -> varifold_weight W' A = varifold_weight (ambient V) A) ->
  (forall g' Dg', is_first_variation_test_field setT g' Dg' ->
    is_measure_integral (total_first_variation W') (rt (fun x : X => dot (g' x) (eta x)))
      (first_variation W' Dg')%:E) ->
  (forall x, W x -> {for x, continuous (f : X -> S)}) ->
  is_first_variation_test_field setT g Dg ->
  compact C -> C `<=` W -> spt g `<=` interior C -> open O -> O `<=` W ->
  W `&` measure_support (varifold_weight (ambient V)) `&` [set x | f x = r] `&` spt g `<=` O ->
  norm_class_all_orders hN hAbs O f ->
  (forall x, O x -> has_norm_differential N abs O f x (Df x)) ->
  (forall x, O x -> is_differential_gradient dot (Df x) (gradf x)) ->
  @allard_local_varifold R n k W (allard_superlevel_varifold V f r) /\
  exists (a l d : R) (I : R -> R),
    [/\ is_measure_integral (total_first_variation W')
          (rt (fun x : X => (if r < f x then 1 else 0) * dot (g x) (eta x))) a%:E,
      0 < d,
      forall h, 0 < h < d ->
        is_measure_subset_integral (ambient V) [set z : GB | r < f z.1 < r + h]
          (rt (fun z : GB => dot ((set_val z.2 : Hom E E) (g z.1)) (gradf z.1))) (I h)%:E,
      h^-1 * I h @[h --> 0^'+] --> l &
      a = first_variation (cut (allard_superlevel_varifold V f r) C) Dg + l].
Proof.
move=> open_W is_V varifold_W' radon_W' open_H C_H H_W same_W same_weight rep continuous_f
  test_g compact_C C_W spt_C open_O O_W level_O class_f diff_f grad_f.
have [measure_V radon_V] := is_V.
pose Ar := [set z : GW | r < f (set_val z).1].
have open_Ar : open Ar.
  apply: open_comp (open_gt (y := r))=> z _.
  have Wz : W (set_val z).1 := set_valP z.
  have cf : {for (set_val z).1, continuous (f : X -> R^o)} := continuous_f _ Wz.
  have inner := continuous_comp (@metric_subset_inclusion_continuous R GB (pi @^-1` W) z)
    (@grassmann_bundle_point_continuous R n k _).
  exact: (continuous_comp inner cf).
have local_Vr : @allard_local_varifold R n k W (allard_superlevel_varifold V f r).
  exact: allard_local_varifold_restrict is_V (open_borel_set open_Ar).
split=> //.
have [chi [Dchi [Nb [K [M [[open_Nb [C_Nb one_Nb]] [compact_K [K_W off_K]]
    [continuous_chi _] _ _]]]]]] :=
  @allard_radial_smooth_localisation R n W C open_W compact_C C_W.
pose ft x : R^o := chi x * f x.
have ft_f x : Nb x -> ft x = f x by move=> Nbx; rewrite /ft one_Nb // mul1r.
have continuous_ft : continuous (ft : X -> S).
  move=> x; case: (pselect (W x))=> [Wx|notWx].
    have cf : {for x, continuous (f : X -> R^o)} := continuous_f x Wx.
    have cchi : {for x, continuous (chi : X -> R^o)} := continuous_chi x.
    exact: cvgM cchi cf.
  have notKx : ~ K x by move=> Kx; exact: notWx (K_W x Kx).
  have closed_K : closed K := compact_closed (@metric_hausdorff R X) compact_K.
  have nbhs_x : nbhs x (~` K) := open_nbhs_nbhs (conj (closed_openC closed_K) notKx).
  have ftx : ft x = 0 by rewrite /ft (off_K x notKx).1 mul0r.
  move=> Q /nbhs_singleton Q0; apply: (filterS _ nbhs_x)=> y notKy /=.
  by rewrite /ft (off_K y notKy).1 mul0r -ftx.
pose O' := O `&` Nb.
have open_O' : open O' := openI open_O open_Nb.
have class_ft : norm_class_all_orders hN hAbs O' ft.
  move=> j; apply: (norm_class_domain_agreement (f := f)).
    by move=> x [_ Nbx]; rewrite ft_f.
  apply: (norm_class_open_restriction (A := O)); first by move=> x [].
    by move=> x O'x; exact: open_norm_domain_interior open_O' O'x.
  exact: class_f j.
have diff_ft x : O' x -> has_norm_differential N abs O' ft x (Df x).
  move=> O'x; apply: (norm_differential_domain_agreement (f := f) hN).
    by move=> y [_ Nby]; rewrite ft_f.
  apply: (norm_differential_restrict (A := O)); first by move=> y [].
    exact: open_norm_domain_interior open_O' O'x.
  exact: diff_f x O'x.1.
have grad_ft x : O' x -> is_differential_gradient dot (Df x) (gradf x).
  by move=> O'x; exact: grad_f x O'x.1.
have measure_ambient : is_measure (ambient V).
  exact: (measure_pushforward_is_measure (set_val : GW -> GB) measure_V).
have spt_W' x : H x -> measure_support (varifold_weight W') x ->
    measure_support (varifold_weight (ambient V)) x.
  move=> Hx spt_x.
  exact: (support_open_agreement (allard_3_1 varifold_W').1
    (measure_pushforward_is_measure pi measure_ambient) open_H Hx same_weight spt_x).
have spt_g_C x : spt g x -> C x := fun gx => @interior_subset X C x (spt_C x gx).
have level_O' : measure_support (varifold_weight W') `&` [set x | ft x = r] `&` spt g `<=` O'.
  move=> x [[spt_x level] gx].
  have Cx := spt_g_C x gx.
  have Nbx := C_Nb x Cx.
  split=> //; apply: level_O; split=> //; split; last by rewrite /= -ft_f.
  by split; [exact: C_W | exact: spt_W' (C_H x Cx) spt_x].
have g_off x : ~ H x -> g x = 0.
  move=> notHx; apply: contrapT=> gx; apply: notHx; apply: C_H; apply: spt_g_C.
  exact: subset_closure.
have is_cutV := allard_local_base_cut_varifold is_V compact_C C_W.
have rep' g' Dg' : is_first_variation_test_field setT g' Dg' -> spt g' `<=` spt g ->
    is_measure_integral (total_first_variation W') (rt (fun x => dot (g' x) (eta x)))
      (first_variation W' Dg')%:E.
  by move=> test_g' _; exact: rep.
have [varifold_A' [a [l [d [I [integral_a positive_d integral_I limit_I identity]]]]]] :=
  slice_superlevel_identity varifold_W' radon_W' rep' continuous_ft test_g open_O' level_O'
    class_ft diff_ft grad_ft.
exists a, l, d, I; split=> //.
- have -> : (fun x : X => (if r < f x then 1 else 0) * dot (g x) (eta x)) =
      (fun x : X => (if r < ft x then 1 else 0) * dot (g x) (eta x)).
    apply: funext=> x; case: (pselect (g x = 0))=> [g0|gx].
      by rewrite g0 (bil0l (inner_bilinear P)) !mulr0.
    by rewrite ft_f //; apply: C_Nb; apply: spt_g_C; exact: subset_closure.
  exact: integral_a.
- move=> h range.
  pose T (z : GB) := dot ((set_val z.2 : Hom E E) (g z.1)) (gradf z.1).
  pose Tf (z : GB) := if r < f z.1 < r + h then T z else 0.
  pose Tft (z : GB) := if r < ft z.1 < r + h then T z else 0.
  have T0 z : g z.1 = 0 -> T z = 0.
    by move=> g0; rewrite /T g0 !linear0 (bil0l (inner_bilinear P)).
  have same_T : Tft = Tf.
    apply: funext=> z; rewrite /Tft /Tf; case: (pselect (g z.1 = 0))=> [g0|gz].
      by rewrite T0 //; case: ifP; case: ifP.
    by rewrite ft_f //; apply: C_Nb; apply: spt_g_C; exact: subset_closure.
  have on_t z : [set z : GB | r < ft z.1 < r + h] z -> Tft z = T z.
    by move=> inside; rewrite /Tft inside.
  have off_t z : ~ [set z : GB | r < ft z.1 < r + h] z -> Tft z = 0.
    by move=> outside; rewrite /Tft ifN //; apply/negP.
  have on_f z : [set z : GB | r < f z.1 < r + h] z -> Tf z = T z.
    by move=> inside; rewrite /Tf inside.
  have off_f z : ~ [set z : GB | r < f z.1 < r + h] z -> Tf z = 0.
    by move=> outside; rewrite /Tf ifN //; apply/negP.
  have total := (real_subset_integral_total W' _ on_t off_t).1 (integral_I h range).
  rewrite same_T in total.
  apply/(real_subset_integral_total (ambient V) _ on_f off_f).
  have open_piH : open (pi @^-1` H).
    by move/continuousP: (@grassmann_bundle_point_continuous R n k); apply.
  have measurable_ambient : measure_measurable (ambient V) (pi @^-1` H).
    apply: pushforward_measurable_from_preimage; apply: (radon_open_measurable radon_V).
    by move/continuousP: (@metric_subset_inclusion_continuous R GB (pi @^-1` W)); apply.
  apply: (allard_local_integral_agreement (varifold_measure varifold_W') measure_ambient
    (radon_open_measurable (varifold_radon varifold_W') open_piH) measurable_ambient
    same_W _ _).1 total.
  by move=> z notHz; rewrite /Tf T0 ?if_same //; exact: g_off.
- rewrite identity; congr (_ + _); symmetry.
  apply: (slice_first_variation_locality
    (allard_local_base_cut_varifold local_Vr compact_C C_W) varifold_A' (@open_interior X C) _
    test_g spt_C)=> A sub.
  have sub_C : A `<=` pi @^-1` C.
    by move=> z Az; apply: (@interior_subset X C); exact: sub.
  rewrite allard_local_base_cut_agreement // /measure_restrict same_W; last first.
    by move=> z [_ Az]; apply: C_H; exact: sub_C.
  rewrite /allard_local_to_ambient /measure_pushforward /allard_superlevel_varifold
    /measure_restrict; congr V.
  apply/seteqP; split=> z [left right].
  - have Nbz : Nb (set_val z).1 by apply: C_Nb; exact: sub_C _ right.
    by split=> //=; rewrite ft_f.
  - have Nbz : Nb (set_val z).1 by apply: C_Nb; exact: sub_C _ right.
    by split=> //=; rewrite -ft_f.
Qed.

Section SliceCore.
Variables (V : set GW -> \bar R) (a b : R) (f : X -> R^o) (O : set X)
  (Df : X -> Hom E R^o) (gradf : X -> E).
Hypotheses (open_W : open W) (is_V : @allard_local_varifold R n k W V)
  (finite_V : forall C : set X, compact C -> C `<=` W -> (variation V C < +oo)%E)
  (ab : a < b) (continuous_f : forall x, W x -> {for x, continuous (f : X -> S)})
  (open_O : open O) (O_W : O `<=` W)
  (level_O : W `&` measure_support (varifold_weight (ambient V)) `&`
    [set x | a <= f x <= b] `<=` O)
  (class_f : norm_class_all_orders hN hAbs O f)
  (diff_f : forall x, O x -> has_norm_differential N abs O f x (Df x))
  (grad_f : forall x, O x -> is_differential_gradient dot (Df x) (gradf x)).

Local Notation spt_V := (measure_support (varifold_weight (ambient V))).
Local Notation psi := (fun z : GB => N ((set_val z.2 : Hom E E) (gradf z.1))).
Local Notation slice r := (allard_superlevel_varifold V f r).
Local Notation band G := (pi @^-1` (G `&` [set x | a < f x < b])).

Let measure_ambient : is_measure (ambient V) :=
  measure_pushforward_is_measure (set_val : GW -> GB) is_V.1.

(** Source for [slice_superlevel_local]: Allard 4.10, p. 441: the
    restriction of V to the relatively open set {(x, S) : r < f(x)} is a
    varifold in W. Supporting lemma. *)
Lemma slice_superlevel_local (r : R) : @allard_local_varifold R n k W (slice r).
Proof.
pose Ar := [set z : GW | r < f (set_val z).1].
have open_Ar : open Ar.
  apply: open_comp (open_gt (y := r))=> z _.
  have Wz : W (set_val z).1 := set_valP z.
  have cf : {for (set_val z).1, continuous (f : X -> R^o)} := continuous_f Wz.
  have inner := continuous_comp (@metric_subset_inclusion_continuous R GB (pi @^-1` W) z)
    (@grassmann_bundle_point_continuous R n k _).
  exact: (continuous_comp inner cf).
exact: allard_local_varifold_restrict is_V (open_borel_set open_Ar).
Qed.

(** Source for [slice_open_above]: f is continuous at the points of W,
    hence G ∩ {x : s < f(x)} is open for open G ⊆ W. Supporting lemma. *)
Lemma slice_open_above (G : set X) (s : R) :
  open G -> G `<=` W -> open (G `&` [set x | s < f x]).
Proof.
move=> open_G G_W; rewrite openE=> x [Gx sx].
have cf : {for x, continuous (f : X -> R^o)} := continuous_f (G_W x Gx).
have Ns : nbhs x [set y : X | s < f y].
  exact: (cf [set t : R^o | s < t] (open_nbhs_nbhs (conj (@open_gt _ s) sx))).
by apply: filterS (filterI (open_nbhs_nbhs (conj open_G Gx)) Ns)=> y [].
Qed.

(** Source for [slice_open_between]: G ∩ {x : s < f(x) < t} is open for
    open G ⊆ W. Supporting lemma. *)
Lemma slice_open_between (G : set X) (s t : R) :
  open G -> G `<=` W -> open (G `&` [set x | s < f x < t]).
Proof.
move=> open_G G_W; rewrite openE=> x [Gx /andP [sx xt]].
have cf : {for x, continuous (f : X -> R^o)} := continuous_f (G_W x Gx).
have Ns : nbhs x [set y : X | s < f y].
  exact: (cf [set t : R^o | s < t] (open_nbhs_nbhs (conj (@open_gt _ s) sx))).
have Nt : nbhs x [set y : X | f y < t].
  exact: (cf [set v : R^o | v < t] (open_nbhs_nbhs (conj (@open_lt _ t) xt))).
apply: filterS (filterI (open_nbhs_nbhs (conj open_G Gx)) (filterI Ns Nt)).
by move=> y [Gy [sy ty]]; split=> //; apply/andP.
Qed.

(** Source for [slice_gradient_bound]: Allard 4.10(2), proof, p. 442:
    |grad f| is bounded on the compact set C ∩ spt ‖V‖ ∩ {x : a ≤ f(x) ≤ b}
    contained in O, by [slice_differential_bound]. Supporting lemma. *)
Lemma slice_gradient_bound (C : set X) (ft : X -> R^o) :
  compact C -> C `<=` W -> continuous (ft : X -> S) -> (forall x, C x -> ft x = f x) ->
  exists2 M : R, 0 <= M & forall x, C x -> spt_V x -> a <= f x <= b -> N (gradf x) <= M.
Proof.
move=> compact_C C_W continuous_ft ft_f.
pose K := C `&` (spt_V `&` [set x | a <= ft x <= b]).
have closed_ab : closed [set x : X | a <= ft x <= b].
  have -> : [set x : X | a <= ft x <= b] =
      (ft @^-1` [set t : R^o | a <= t]) `&` (ft @^-1` [set t : R^o | t <= b]).
    by apply/seteqP; split=> x /=; [move/andP | move=> [-> ->]].
  apply: closedI; (apply: preimage_closed; first by move=> x _; exact: continuous_ft).
    exact: closed_ge.
  exact: closed_le.
have compact_K : compact K.
  by apply: compact_closedI=> //; apply: closedI=> //; exact: measure_support_closed.
have K_O : K `<=` O.
  move=> x [Cx [sx abx]]; apply: level_O; split; first by split; [exact: C_W|].
  by rewrite /= -ft_f.
have [B B0 bound] := slice_differential_bound compact_K K_O class_f diff_f.
exists B=> // x Cx sx abx.
have Kx : K x by split=> //; split=> //; rewrite /= ft_f.
have := bound x Kx (gradf x).
rewrite (grad_f (K_O x Kx)) -(inner_norm_sqr P) ger0_norm ?sqr_ge0 //.
have := inner_norm_nonnegative P (gradf x); nra.
Qed.

Section SliceCut.
Variables (C : set X) (W' : set GB -> \bar R) (H : set X) (eta : E -> E) (ft : X -> R^o)
  (M : R).
Hypotheses (compact_C : compact C) (C_W : C `<=` W)
  (varifold_W' : is_varifold W') (radon_W' : is_radon_measure (total_first_variation W'))
  (open_H : open H) (C_H : C `<=` H) (H_W : H `<=` W)
  (same_W : forall A : set GB, A `<=` pi @^-1` H -> W' A = ambient V A)
  (same_weight : forall A : set X, A `<=` H ->
    varifold_weight W' A = varifold_weight (ambient V) A)
  (same_delta : forall A : set X, A `<=` H -> total_first_variation W' A = variation V A)
  (rep : forall g Dg, is_first_variation_test_field setT g Dg ->
    is_measure_integral (total_first_variation W') (rt (fun x : X => dot (g x) (eta x)))
      (first_variation W' Dg)%:E)
  (eta_bound : forall x, N (eta x) <= 1)
  (continuous_ft : continuous (ft : X -> S)) (ft_f : forall x, C x -> ft x = f x)
  (M0 : 0 <= M)
  (bound_M : forall x, C x -> spt_V x -> a <= f x <= b -> N (gradf x) <= M).

Local Notation mC := (measure_with_density (cut V C) (rt psi)).
Local Notation muG G := (measure_restrict mC (band G)).
Local Notation DG G r := (positive_radius_lower_limit
  (fun h => (muG G [set z : GB | (r < ft z.1 < r + h)%R] / h%:E)%E)).

Let is_cut : is_varifold (cut V C) := allard_local_base_cut_varifold is_V compact_C C_W.
Let measure_cut : is_measure (cut V C) := varifold_measure is_cut.
Let radon_cut : is_radon_measure (cut V C) := varifold_radon is_cut.

(** Source for [slice_cut_density_ae]: |S(grad f(x))| ≥ 0. Supporting
    lemma. *)
Lemma slice_cut_density_ae :
  measure_almost_everywhere (cut V C) (partial_extended_nonnegative_locus (rt psi)).
Proof.
apply: (measure_almost_everywhere_mono measure_cut _ (measure_almost_everywhere_true measure_cut)).
move=> z _; exists (psi z)%:E; split; first exact/real_total_integrand_graph.
by rewrite lee_fin; exact: inner_norm_nonnegative.
Qed.

(** Source for [slice_cut_density_measure]: Federer 2.4.10, p. 85: the
    measure A ↦ ∫_A |S(grad f(x))| dV_C(x, S) for the compact cut V_C of V.
    Supporting lemma. *)
Lemma slice_cut_density_measure : is_measure mC.
Proof.
apply: (measure_with_density_is_measure measure_cut).
exact: slice_cut_density_ae.
Qed.

(** Source for [slice_cut_support]: Allard 3.1, p. 429: V_C is carried by
    the points (x, S) with x ∈ C ∩ spt ‖V‖. Supporting lemma. *)
Lemma slice_cut_support :
  measure_almost_everywhere (cut V C) [set z : GB | C z.1 /\ spt_V z.1].
Proof.
have [measure_V radon_V] := is_V.
have [measure_wW radon_wW] := allard_3_1 varifold_W'.
have null := radon_support_complement_null measure_wW radon_wW.
have outside : cut V C (~` (pi @^-1` C)) = 0%E.
  rewrite /allard_local_base_cut /allard_local_compact_cut /measure_pushforward
    /measure_restrict (_ : _ `&` _ = set0) ?measure_empty //.
  by apply/seteqP; split=> z // [Cz notCz].
have inside : cut V C (pi @^-1` (C `&` ~` spt_V)) = 0%E.
  rewrite allard_local_base_cut_agreement; last by move=> z [].
  change (varifold_weight (ambient V) (C `&` ~` spt_V) = 0%E).
  rewrite -same_weight; last by move=> x [Cx _]; exact: C_H.
  apply/eqP; rewrite eq_le measure_nonnegative // andbT -null.
  apply: (measure_mono measure_wW)=> x [Cx notsx] sWx; apply: notsx.
  exact: (support_open_agreement measure_wW
    (measure_pushforward_is_measure pi measure_ambient) open_H (C_H Cx) same_weight sWx).
have cover : ~` [set z : GB | C z.1 /\ spt_V z.1] `<=`
    (~` (pi @^-1` C)) `|` (pi @^-1` (C `&` ~` spt_V)).
  move=> z notP; case: (pselect (C z.1))=> Cz; [right | left] => //.
  by split=> // sz; exact: notP.
apply/eqP; rewrite eq_le measure_nonnegative // andbT.
by apply: le_trans (measure_binary_cover measure_cut cover) _; rewrite outside inside adde0.
Qed.

(** Source for [slice_cut_psi_bound]: |S(grad f(x))| ≤ |grad f(x)| ≤ M for
    V_C almost all (x, S) with a < f(x) < b. Supporting lemma. *)
Lemma slice_cut_psi_bound :
  measure_almost_everywhere (cut V C) [set z : GB | a < f z.1 < b -> psi z <= M].
Proof.
apply: (measure_almost_everywhere_mono measure_cut _ slice_cut_support)=> z [Cz sz] abz.
apply: le_trans (slice_projector_norm z (gradf z.1)) _.
apply: bound_M=> //; case/andP: abz=> az zb; apply/andP; split; exact: ltW.
Qed.

(** Source for [slice_cut_band_open]: π^{-1}[G ∩ {x : a < f(x) < b}] is
    open for open G ⊆ W. Supporting lemma. *)
Lemma slice_cut_band_open (G : set X) : open G -> G `<=` W -> open (band G).
Proof.
move=> open_G G_W; move/continuousP: (@grassmann_bundle_point_continuous R n k); apply.
exact: slice_open_between.
Qed.

(** Source for [slice_cut_finite]: the measure μ_G = (|S(grad f)| V_C)
    restricted to π^{-1}[G ∩ {x : a < f(x) < b}] is finite. Supporting
    lemma. *)
Lemma slice_cut_finite (G : set X) : open G -> G `<=` W -> (muG G setT < +oo)%E.
Proof.
move=> open_G G_W.
have measurable_band := radon_open_measurable radon_cut (slice_cut_band_open open_G G_W).
rewrite /measure_restrict setIT (measure_with_density_laws (cut V C) (rt psi) (band G)).
apply: le_lt_trans (slice_density_bound measure_cut measurable_band M0 _) _.
  apply: (measure_almost_everywhere_mono measure_cut _ slice_cut_psi_bound).
  by move=> z hz [_ abz]; exact: hz.
have finite_cut : (cut V C setT < +oo)%E.
  have -> : cut V C setT = cut V C (pi @^-1` C).
    rewrite /allard_local_base_cut /allard_local_compact_cut /measure_pushforward
      /measure_restrict; congr V.
    by apply/seteqP; split=> z [h1 h2]; split.
  exact: (radon_compact_finite radon_cut (@grassmann_bundle_point_proper R n k C compact_C)).
have fin : cut V C (band G) \is a fin_num.
  rewrite ge0_fin_numE ?measure_nonnegative //.
  exact: le_lt_trans (measure_mono measure_cut (subsetT _)) finite_cut.
by rewrite -(fineK fin) -EFinM ltry.
Qed.

(** Source for [slice_cut_measurable]: the function (x, S) ↦ ft(x) is
    continuous, hence measurable for μ_G. Supporting lemma. *)
Lemma slice_cut_measurable (G : set X) :
  is_measure_measurable_function (muG G)
    (partial_function_total ((fun z : GB => ft z.1) : GB -> S)).
Proof.
have measure_mu := measure_restrict_is_measure slice_cut_density_measure (band G).
split.
- by rewrite /measure_almost_everywhere partial_function_total_domain setCT measure_empty.
- move=> U open_U; rewrite partial_function_total_preimage.
  apply: measure_restrict_measurable.
  apply: (measure_with_density_measurable measure_cut slice_cut_density_ae).
  apply: (radon_open_measurable radon_cut).
  have cont : continuous ((fun z : GB => ft z.1) : GB -> S).
    move=> z; apply: (@continuous_comp _ _ _ pi (ft : X -> S) z).
      exact: (@grassmann_bundle_point_continuous R n k z).
    exact: continuous_ft.
  by move/continuousP: cont; apply.
Qed.

(** Source for [slice_cut_DG_finite]: Federer 2.9.19, p. 163, through the
    distribution function of μ_G (Federer 2.5.18(3), p. 112): the lower
    right derivate h^{-1} μ_G{(x, S) : r < f(x) < r + h} is finite for
    L^1 almost all r. Supporting lemma. *)
Lemma slice_cut_DG_finite (G : set X) : open G -> G `<=` W ->
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set r | (DG G r < +oo)%E].
Proof.
move=> open_G G_W.
have hm := measure_restrict_is_measure slice_cut_density_measure (band G).
have hfin := slice_cut_finite open_G G_W.
have hu := slice_cut_measurable G.
have [_ [_ hD]] := @current_slice_monotone_distribution_derivative_properties R GB (muG G)
  (fun z : GB => ft z.1) hm hfin.
apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _ hD)=> r [v [_ hv]].
apply: le_lt_trans (ltry v).
exact: (@current_slice_monotone_radial_liminf_le_derivative R GB (muG G) (fun z : GB => ft z.1)
  hm hfin hu r v hv).
Qed.

(** Source for [slice_cut_DG_ge0]: the lower right derivate is
    nonnegative. Supporting lemma. *)
Lemma slice_cut_DG_ge0 (G : set X) r : (0 <= DG G r)%E.
Proof.
apply: positive_radius_lower_nonnegative=> h h0.
apply: mule_ge0.
  exact: measure_nonnegative (measure_restrict_is_measure slice_cut_density_measure _) _.
by rewrite inver gt_eqF // lee_fin invr_ge0 ltW.
Qed.

(** Source for [slice_cut_band_mass]: for G ⊆ C, the μ measure of
    π^{-1}[G ∩ {x : a < f(x) < b}] is the integral of |S(grad f(x))| over
    that set with respect to V. Supporting lemma. *)
Lemma slice_cut_band_mass (G : set X) : G `<=` C ->
  mC (band G) = msui (ambient V) (band G) (rt psi).
Proof.
move=> G_C.
have sub : band G `<=` pi @^-1` C by move=> z [Gz _]; exact: G_C.
rewrite (@allard_local_base_cut_density_agreement R n k W V C (band G) (rt psi) is_V
  compact_C C_W sub).
exact: measure_with_density_laws.
Qed.

(** Source for [slice_cut_between]: μ_G{(x, S) : a < f(x) < b} equals
    μ(π^{-1}[G ∩ {x : a < f(x) < b}]) for G ⊆ C. Supporting lemma. *)
Lemma slice_cut_between (G : set X) : G `<=` C ->
  muG G [set z : GB | a < ft z.1 < b] = mC (band G).
Proof.
move=> G_C; rewrite /measure_restrict (_ : band G `&` _ = band G) //.
by apply/setIidl=> z [Gz abz] /=; rewrite ft_f //; exact: G_C.
Qed.

(** Source for [slice_cut_open_band]: for a < r < r + h < b and G ⊆ C,
    μ_G{(x, S) : r < f(x) < r + h} is the integral of |S(grad f(x))| over
    π^{-1}[G] ∩ {(x, S) : r < f(x) < r + h} with respect to V. Supporting
    lemma. *)
Lemma slice_cut_open_band (G : set X) (r h : R) : G `<=` C -> a <= r -> r + h <= b ->
  muG G [set z : GB | r < ft z.1 < r + h] =
    measure_subset_upper_integral (ambient V)
      (pi @^-1` G `&` [set z : GB | r < f z.1 < r + h]) (rt psi).
Proof.
move=> G_C ar rhb.
rewrite /measure_restrict (_ : band G `&` _ = pi @^-1` G `&` [set z : GB | r < f z.1 < r + h]).
  have sub : pi @^-1` G `&` [set z : GB | r < f z.1 < r + h] `<=` pi @^-1` C.
    by move=> z [Gz _]; exact: G_C.
  rewrite (@allard_local_base_cut_density_agreement R n k W V C _ (rt psi) is_V
    compact_C C_W sub).
  exact: measure_with_density_laws.
apply/seteqP; split=> z.
- move=> [[Gz _] rz]; have Cz : C z.1 by exact: G_C.
  by split=> //; rewrite /= -ft_f.
- move=> [Gz /andP [rz zh]]; have Cz : C z.1 by exact: G_C.
  split; last by rewrite /= ft_f //; apply/andP.
  split=> //; apply/andP; split; [exact: le_lt_trans ar rz | exact: lt_le_trans zh rhb].
Qed.

Let measure_delta : is_measure (total_first_variation W') :=
  total_first_variation_is_measure varifold_W'.

(** Source for [slice_cut_pointwise]: Allard 4.10(2), proof, p. 442: for
    open G ⊆ int C and a < r < b,
    ‖δ(V ⌞ {r < f})‖(G) ≤ ‖δV‖(G ∩ {x : r < f(x)})
      + liminf_{h → 0+} h^{-1} μ_G{(x, S) : r < f(x) < r + h},
    from the identity of 4.10(1) localised by [slice_localised_identity].
    Supporting lemma. *)
Lemma slice_cut_pointwise (G : set X) (r : R) :
  open G -> G `<=` interior C -> a < r -> r < b ->
  (variation (slice r) G <= variation V (G `&` [set x | (r < f x)%R]) + DG G r)%E.
Proof.
move=> open_G G_C ar rb.
have GC : G `<=` C by move=> x /G_C /interior_subset.
have G_W : G `<=` W by move=> x /GC /C_W.
rewrite (allard_local_total_first_variationE (slice_superlevel_local r) compact_C C_W G_C).
rewrite total_first_variation_open //.
apply: ge_ereal_sup=> _ [g [Dg [[test_g spt_g bound_g] ->]]].
have level : W `&` spt_V `&` [set x | f x = r] `&` spt g `<=` O.
  move=> x [[[Wx sx] fx] _]; apply: level_O; split; first by split.
  by rewrite /= fx; apply/andP; split; exact: ltW.
have spt_C : spt g `<=` interior C by move=> x /spt_g /G_C.
have [_ [a' [l [d [I [int_a d0 int_I lim_I sum_a]]]]]] :=
  slice_localised_identity open_W is_V varifold_W' radon_W' open_H C_H H_W same_W same_weight
    rep continuous_f test_g compact_C C_W spt_C open_O O_W level class_f diff_f grad_f.
have measurable_A : measure_measurable (total_first_variation W') (G `&` [set x | r < f x]).
  exact: (radon_open_measurable radon_W' (slice_open_above (s := r) open_G G_W)).
have bound_a : (`|a'|%:E <= variation V (G `&` [set x | (r < f x)%R]))%E.
  rewrite -same_delta; last by move=> x [/GC /C_H].
  rewrite -[X in (_ <= X)%E]mul1e.
  apply: (slice_integral_abs_bound measure_delta measurable_A ltr01 _ _ int_a).
    move=> x notA; case: (pselect (G x))=> Gx.
      have -> : (r < f x) = false by apply/negbTE/negP=> rf; exact: notA.
      by rewrite mul0r.
    have g0 : g x = 0 by apply: test_field_zero_off_support=> /spt_g.
    by rewrite g0 (bil0l (inner_bilinear P)) mulr0.
  move=> x [Gx rf]; rewrite rf mul1r.
  apply: le_trans (inner_cauchy P (g x) (eta x)) _.
  have := bound_g x; have := eta_bound x; have := inner_norm_nonnegative P (g x).
  have := inner_norm_nonnegative P (eta x); nra.
have bound_l : (`|l|%:E <= DG G r)%E.
  have d'0 : 0 < Num.min d (b - r) by rewrite lt_min d0 subr_gt0.
  apply: (slice_limit_liminf lim_I d'0)=> h /andP [h0 hd'].
  have hd : h < d by apply: lt_le_trans hd' _; rewrite ge_min lexx.
  have hb : r + h <= b.
    have : h < b - r by apply: lt_le_trans hd' _; rewrite ge_min lexx orbT.
    lra.
  rewrite (slice_cut_open_band GC (ltW ar) hb).
  rewrite normrM ger0_norm ?invr_ge0 ?(ltW h0) // EFinM inver gt_eqF // muleC.
  apply: lee_wpmul2r; first by rewrite lee_fin invr_ge0 ltW.
  have hhd : 0 < h < d by rewrite h0 hd.
  have int_h := int_I h hhd.
  have [J [int_J abs_J]] := subset_integral_absolute_bound measure_ambient int_h.
  apply: le_trans abs_J _.
  have eqJ : msui (ambient V) [set z : GB | r < f z.1 < r + h]
      (partial_extended_function_absolute_value
        (rt (fun z : GB => dot ((set_val z.2 : Hom E E) (g z.1)) (gradf z.1)))) = J.
    exact: (slice_integral_upper int_J).
  rewrite -eqJ slice_subset_abs slice_subset_real.
  apply: (slice_subset_upper_le2 measure_ambient).
  apply: (measure_almost_everywhere_mono measure_ambient _
    (measure_almost_everywhere_true measure_ambient))=> z _ /=.
  case: (pselect ([set z : GB | r < f z.1 < r + h] z))=> A1z; last first.
    rewrite (asboolF A1z).
    case: (pselect ((pi @^-1` G `&` [set z : GB | r < f z.1 < r + h]) z))=> A2z.
      by rewrite (asboolT A2z) lee_fin; exact: inner_norm_nonnegative.
    by rewrite (asboolF A2z).
  rewrite (asboolT A1z).
  case: (pselect (G z.1))=> Gz; last first.
    have g0 : g z.1 = 0 by apply: test_field_zero_off_support=> /spt_g.
    rewrite g0 !linear0 (bil0l (inner_bilinear P)) normr0.
    have A2z : ~ (pi @^-1` G `&` [set z : GB | r < f z.1 < r + h]) z by case.
    by rewrite (asboolF A2z).
  rewrite asboolT; last by split.
  rewrite lee_fin -(allard_2_3_1 (projection_grassmannP z.2) (g z.1) (gradf z.1)).
  apply: le_trans (inner_cauchy P _ _) _.
  have := slice_projector_norm z (g z.1); have := bound_g z.1.
  have := inner_norm_nonnegative P ((set_val z.2 : Hom E E) (g z.1)).
  have := inner_norm_nonnegative P ((set_val z.2 : Hom E E) (gradf z.1)); nra.
have fv_eq : first_variation (cut (slice r) C) Dg = a' - l by rewrite sum_a addrK.
rewrite fv_eq; apply: le_trans (leeD bound_a bound_l); rewrite -EFinD lee_fin.
have := ler_norm a'; have := ler_norm (- l); rewrite normrN; lra.
Qed.

(** Source for [slice_cut_borel]: Allard 4.10(2), proof, p. 442: the
    estimate of 4.10(2) for Borel sets B ⊆ int C. It follows from
    [slice_cut_pointwise] for open sets G ⊇ B with ‖δV‖(G ∖ B) and
    ‖V‖(G ∖ B) small (Federer 2.2.5), and from the interval estimate of
    Federer 4.2.1 for μ_G. Supporting lemma. *)
Lemma slice_cut_borel (B : set X) : borel_set B -> B `<=` interior C ->
  (msui L1 `]a, b[ (total (fun r : R => variation (slice r) B)) <=
    mC (band B) +
      msui L1 `]a, b[ (total (fun r : R => variation V (B `&` [set x | (r < f x)%R]))))%E.
Proof using All.
move=> borel_B B_C.
have hL := lebesgue_scalar_is_measure R.
have BC : B `<=` C by move=> x /B_C /interior_subset.
have [measure_wW radon_wW] := allard_3_1 varifold_W'.
have borel_delta := radon_borel_regular measure_delta radon_W'.
have borel_wW := radon_borel_regular measure_wW radon_wW.
have finite_delta : (total_first_variation W' B < +oo)%E.
  exact: le_lt_trans (measure_mono measure_delta BC) (radon_compact_finite radon_W' compact_C).
have finite_wW : (varifold_weight W' B < +oo)%E.
  exact: le_lt_trans (measure_mono measure_wW BC) (radon_compact_finite radon_wW compact_C).
apply/lee_addgt0Pr=> e e0.
have ba0 : 0 < b - a by rewrite subr_gt0.
have M10 : 0 < M + 1 by apply: le_lt_trans M0 _; rewrite ltrDl.
pose e1 := e / 2 / (b - a).
pose e2 := e / 2 / (M + 1).
have e10 : 0 < e1 by rewrite /e1 !divr_gt0.
have e20 : 0 < e2 by rewrite /e2 !divr_gt0.
have [G1 [open_G1 B_G1 small_G1]] := slice_radon_outer measure_delta radon_W'
  (borel_regular_borel_measurable measure_delta borel_delta borel_B) finite_delta e10.
have [G2 [open_G2 B_G2 small_G2]] := slice_radon_outer measure_wW radon_wW
  (borel_regular_borel_measurable measure_wW borel_wW borel_B) finite_wW e20.
pose G := G1 `&` G2 `&` interior C.
have open_G : open G by apply: openI; [exact: openI | exact: open_interior].
have B_G : B `<=` G.
  by move=> x Bx; split; [split; [exact: B_G1 | exact: B_G2] | exact: B_C].
have G_C : G `<=` interior C by move=> x [].
have GC : G `<=` C by move=> x /G_C /interior_subset.
have G_W : G `<=` W by move=> x /GC /C_W.
have GB_H : G `\` B `<=` H by move=> x [/GC /C_H].
have small_delta : (total_first_variation W' (G `\` B) <= e1%:E)%E.
  apply: le_trans small_G1; apply: (measure_mono measure_delta).
  by move=> x [[[G1x _] _] nBx].
have small_wW : (varifold_weight W' (G `\` B) <= e2%:E)%E.
  apply: le_trans small_G2; apply: (measure_mono measure_wW).
  by move=> x [[[_ G2x] _] nBx].
have measure_var := allard_local_total_first_variation_is_measure is_V.
have point : measure_almost_everywhere L1 [set r : R | `]a, b[%classic r ->
    (variation (slice r) B <= variation V (B `&` [set x | (r < f x)%R]) +
      (e1%:E + (fine (DG G r))%:E))%E].
  apply: (measure_almost_everywhere_mono hL _ (slice_cut_DG_finite open_G G_W)).
  move=> r fin_r; rewrite /= in_itv /= => /andP [ar rb].
  have DG0 := slice_cut_DG_ge0 G r.
  rewrite fineK; last by rewrite ge0_fin_numE.
  have measure_slice := allard_local_total_first_variation_is_measure
    (slice_superlevel_local r).
  apply: le_trans (measure_mono measure_slice B_G) _.
  apply: le_trans (slice_cut_pointwise open_G G_C ar rb) _.
  rewrite addeA; apply: leeD2r.
  have cover : G `&` [set x | (r < f x)%R] `<=`
      (B `&` [set x | (r < f x)%R]) `|` (G `\` B).
    by move=> x [Gx rx]; case: (pselect (B x))=> Bx; [left | right].
  apply: le_trans (measure_binary_cover measure_var cover) _.
  by apply: leeD2l; rewrite -same_delta.
apply: le_trans (slice_subset_upper_le hL point) _.
have nonneg_var r : (0 <= variation V (B `&` [set x | (r < f x)%R]))%E.
  exact: measure_nonnegative measure_var _.
have nonneg_e1 (r : R) : (0 <= e1%:E)%E by rewrite lee_fin ltW.
have nonneg_DG r : (0 <= (fine (DG G r))%:E)%E.
  by rewrite lee_fin fine_ge0 // slice_cut_DG_ge0.
have nonneg_rest r : (0 <= e1%:E + (fine (DG G r))%:E)%E.
  exact: adde_ge0 (nonneg_e1 r) (nonneg_DG r).
apply: le_trans (slice_subset_upper_add hL _ nonneg_var nonneg_rest) _.
rewrite -addeA (addeCA (mC (band B))); apply: leeD2l.
apply: le_trans (slice_subset_upper_add hL _ nonneg_e1 nonneg_DG) _.
rewrite slice_subset_constant ?lee_fin ?(ltW e10) //; last first.
  exact: lebesgue_scalar_open_interval_measurable.
rewrite (lebesgue_scalar_open_interval (ltW ab)) -EFinM.
have eqDG : msui L1 `]a, b[ (total (fun r : R => (fine (DG G r))%:E)) =
    msui L1 `]a, b[ (rt (fun r : R => fine (DG G r))).
  by rewrite slice_subset_real.
rewrite eqDG.
have hm := measure_restrict_is_measure slice_cut_density_measure (band G).
have hfin := slice_cut_finite open_G G_W.
have hu := slice_cut_measurable G.
have ae : measure_almost_everywhere L1 [set r | ((fine (DG G r))%:E <=
    1%:E * positive_radius_lower_limit
      (fun h => muG G [set z : GB | (r < ft z.1 < r + h)%R] / h%:E))%E].
  apply: (measure_almost_everywhere_mono hL _ (slice_cut_DG_finite open_G G_W))=> r fin_r.
  by rewrite /= mul1e fineK // ge0_fin_numE // slice_cut_DG_ge0.
have monotone := @current_slice_monotone_open_interval_upper_integral R GB (muG G)
  (fun z : GB => ft z.1) _ 1 a b hm hfin hu ler01 ae.
rewrite /current_slice_monotone_between in monotone.
apply: le_trans (leeD2l _ monotone) _.
rewrite mul1e /= (slice_cut_between GC).
have cover_band : band G `<=` band B `|` band (G `\` B).
  by move=> z [Gz abz]; case: (pselect (B z.1))=> Bz; [left | right].
apply: le_trans (leeD2l _ (measure_binary_cover slice_cut_density_measure cover_band)) _.
have small_band : (mC (band (G `\` B)) <= (M * e2)%:E)%E.
  rewrite (measure_with_density_laws (cut V C) (rt psi) (band (G `\` B))).
  have borel_GB : borel_set (pi @^-1` (G `\` B)).
    apply: continuous_borel_preimage; first exact: grassmann_bundle_point_continuous.
    exact: borel_set_difference (open_borel_set open_G) borel_B.
  have measurable_GB := borel_regular_borel_measurable measure_cut
    (radon_borel_regular measure_cut radon_cut) borel_GB.
  apply: (@le_trans _ _ (msui (cut V C) (pi @^-1` (G `\` B)) (total (fun _ => M%:E)))).
    rewrite slice_subset_real.
    apply: (slice_subset_upper_le2 measure_cut).
    apply: (measure_almost_everywhere_mono measure_cut _ slice_cut_psi_bound)=> z bound_z /=.
    case: (pselect (band (G `\` B) z))=> bz; last first.
      rewrite (asboolF bz).
      case: (pselect ((pi @^-1` (G `\` B)) z))=> pz; last by rewrite (asboolF pz).
      by rewrite (asboolT pz) lee_fin.
    rewrite (asboolT bz) asboolT; last by case: bz.
    by rewrite lee_fin; apply: bound_z; case: bz.
  rewrite slice_subset_constant ?lee_fin // EFinM.
  apply: lee_wpmul2l; first by rewrite lee_fin.
  rewrite allard_local_base_cut_agreement; last by move=> z [Gz _]; exact: GC.
  change (varifold_weight (ambient V) (G `\` B) <= e2%:E)%E.
  by rewrite -same_weight.
apply: le_trans (leeD2l _ (leeD2l _ small_band)) _.
rewrite addeCA -EFinD; apply: leeD2l; rewrite lee_fin.
have h1 : e1 * (b - a) = e / 2 by rewrite /e1 divfK // (gt_eqF ba0).
have h2 : e2 * (M + 1) = e / 2 by rewrite /e2 divfK // (gt_eqF M10).
exact: slice_epsilon_split (ltW e20) M0 h1 h2.
Qed.

(** Source for [slice_cut_finite_slices]: Allard 4.10(2), proof, p. 442:
    ‖δ(V ⌞ {r < f})‖(int C) < ∞ for L^1 almost all r ∈ ]a, b[, by
    [slice_cut_pointwise] for G = int C. Supporting lemma. *)
Lemma slice_cut_finite_slices :
  measure_almost_everywhere_on L1 `]a, b[
    [set r | (variation (slice r) (interior C) < +oo)%E].
Proof using All.
have hL := lebesgue_scalar_is_measure R.
apply/measure_almost_everywhere_on_implication.
have open_int := @open_interior _ C.
have int_W : interior C `<=` W by move=> x /interior_subset /C_W.
apply: (measure_almost_everywhere_mono hL _ (slice_cut_DG_finite open_int int_W)).
move=> r fin_r; rewrite /= in_itv /= => /andP [ar rb].
apply: le_lt_trans (slice_cut_pointwise open_int (@subset_refl _ _) ar rb) _.
apply: lte_add_pinfty=> //.
apply: le_lt_trans (finite_V compact_C C_W).
apply: (measure_mono (allard_local_total_first_variation_is_measure is_V)).
by move=> x [/interior_subset].
Qed.

End SliceCut.

(** Source for [slice_core]: Allard 4.10(2), proof, p. 442, for one
    compact set C ⊆ W: ‖δ(V ⌞ {r < f})‖(int C) < ∞ for L^1 almost all
    r ∈ ]a, b[, and the estimate of 4.10(2) for Borel sets B ⊆ int C.
    The varifold of R^n agreeing with V near C is supplied by
    [allard_radial_local_varifold], η by 4.3(2), and the extension of f
    from a neighbourhood of C by [allard_radial_smooth_localisation].
    Supporting lemma. *)
Lemma slice_core (C : set X) : compact C -> C `<=` W ->
  measure_almost_everywhere_on L1 `]a, b[
    [set r | (variation (slice r) (interior C) < +oo)%E] /\
  forall B : set X, borel_set B -> B `<=` interior C ->
    (msui L1 `]a, b[ (total (fun r : R => variation (slice r) B)) <=
      msui (ambient V) (band B) (rt psi) +
        msui L1 `]a, b[ (total (fun r : R => variation V (B `&` [set x | (r < f x)%R]))))%E.
Proof.
move=> compact_C C_W.
have [W' [H [varifold_W' radon_W' [open_H [C_H H_W]] same_W [same_weight same_delta]]]] :=
  allard_radial_local_varifold is_V open_W compact_C C_W finite_V.
have [eta [eta_bound _ _ rep]] := allard_4_3_2 varifold_W' radon_W'.
have [chi [Dchi [Nb [K [M' [[open_Nb [C_Nb one_Nb]] [compact_K [K_W off_K]]
    [continuous_chi _] _ _]]]]]] :=
  @allard_radial_smooth_localisation R n W C open_W compact_C C_W.
pose ft x : R^o := chi x * f x.
have ft_f x : C x -> ft x = f x.
  by move=> Cx; rewrite /ft one_Nb ?mul1r //; exact: C_Nb.
have continuous_ft : continuous (ft : X -> S).
  move=> x; case: (pselect (W x))=> [Wx|notWx].
    have cf : {for x, continuous (f : X -> R^o)} := continuous_f Wx.
    have cchi : {for x, continuous (chi : X -> R^o)} := continuous_chi x.
    exact: cvgM cchi cf.
  have notKx : ~ K x by move=> Kx; exact: notWx (K_W x Kx).
  have closed_K : closed K := compact_closed (@metric_hausdorff R X) compact_K.
  have nbhs_x : nbhs x (~` K) := open_nbhs_nbhs (conj (closed_openC closed_K) notKx).
  have ftx : ft x = 0 by rewrite /ft (off_K x notKx).1 mul0r.
  move=> Q /nbhs_singleton Q0; apply: (filterS _ nbhs_x)=> y notKy /=.
  by rewrite /ft (off_K y notKy).1 mul0r -ftx.
have [M M0 bound_M] := slice_gradient_bound compact_C C_W continuous_ft ft_f.
split.
  exact: (@slice_cut_finite_slices C W' H eta ft M compact_C C_W varifold_W' radon_W'
    open_H C_H H_W same_W same_weight same_delta rep eta_bound continuous_ft ft_f M0 bound_M).
move=> B borel_B B_C.
have BC : B `<=` C by move=> x /B_C /interior_subset.
rewrite -(@slice_cut_band_mass C compact_C C_W B BC).
exact: (@slice_cut_borel C W' H eta ft M compact_C C_W varifold_W' radon_W'
    open_H C_H H_W same_W same_weight same_delta rep eta_bound continuous_ft ft_f M0 bound_M
    B borel_B B_C).
Qed.

(** Source for [slice_main]: Allard 4.10(2), p. 441, and its proof,
    p. 442: both assertions of 4.10(2), from [slice_core] by an
    exhaustion of W by compact sets. Supporting lemma. *)
Lemma slice_main :
  measure_almost_everywhere_on L1 `]a, b[
    [set r | forall D : set X, compact D -> D `<=` W -> (variation (slice r) D < +oo)%E] /\
  forall B : set X, borel_set B -> B `<=` W ->
    (msui L1 `]a, b[ (total (fun r : R => variation (slice r) B)) <=
      msui (ambient V) (pi @^-1` (B `&` [set x | (a < f x < b)%R])) (rt psi) +
        msui L1 `]a, b[ (total (fun r : R => variation V (B `&` [set x | (r < f x)%R]))))%E.
Proof using All.
have hL := lebesgue_scalar_is_measure R.
have [Cs [Cs_W Cs_mono Cs_cover]] := slice_compact_exhaustion open_W.
have measure_slice r := allard_local_total_first_variation_is_measure (slice_superlevel_local r).
split.
  pose P j := [set r : R | `]a, b[%classic r -> (variation (slice r) (interior (Cs j)) < +oo)%E].
  have ae_j j : measure_almost_everywhere L1 (P j).
    have [compact_j j_W] := Cs_W j.
    exact/measure_almost_everywhere_on_implication/(slice_core compact_j j_W).1.
  have all_j := measure_almost_everywhere_countable hL (countableP [set: nat]) (fun j _ => ae_j j).
  apply/measure_almost_everywhere_on_implication.
  apply: (measure_almost_everywhere_mono hL _ all_j)=> r all_r ab_r D compact_D D_W.
  have [j D_j] := Cs_cover D compact_D D_W.
  apply: le_lt_trans (measure_mono (measure_slice r) D_j) _.
  exact: (all_r j Logic.I ab_r).
move=> B borel_B B_W.
have RHS0 : (0 <= msui (ambient V) (pi @^-1` (B `&` [set x | (a < f x < b)%R])) (rt psi) +
    msui L1 `]a, b[ (total (fun r : R => variation V (B `&` [set x | (r < f x)%R]))))%E.
  apply: adde_ge0.
    rewrite slice_subset_real; apply: (slice_subset_upper_ge0 measure_ambient)=> z.
    by rewrite lee_fin; exact: inner_norm_nonnegative.
  apply: (slice_subset_upper_ge0 hL)=> r.
  exact: measure_nonnegative (allard_local_total_first_variation_is_measure is_V) _.
move: RHS0; set RHS := (_ + _)%E=> RHS0.
case: (eqVneq RHS +oo%E)=> [-> | RHS_finite]; first exact: leey.
have RHS_num : RHS \is a fin_num by rewrite ge0_fin_numE // lt_neqAle RHS_finite leey.
pose F j r := if `[< `]a, b[%classic r >] then variation (slice r) (B `&` interior (Cs j))
  else 0%E.
pose F0 r := if `[< `]a, b[%classic r >] then variation (slice r) B else 0%E.
have eqF0 : msui L1 `]a, b[ (total (fun r : R => variation (slice r) B)) =
    measure_upper_integral L1 (total F0) by rewrite slice_subset_total.
rewrite eqF0 -(fineK RHS_num).
apply: (nonnegative_upper_integral_increasing_bound hL (F := F)).
- move=> j r; rewrite /F; case: (pselect (`]a, b[%classic r))=> ab_r.
    by rewrite asboolT //; exact: measure_nonnegative (measure_slice r) _.
  by rewrite asboolF.
- move=> i j ij r; rewrite /F; case: (pselect (`]a, b[%classic r))=> ab_r.
    rewrite !asboolT //; apply: (measure_mono (measure_slice r)).
    by apply: setIS; apply: interiorS; exact: Cs_mono.
  by rewrite !asboolF.
- move=> r; rewrite /F /F0; case: (pselect (`]a, b[%classic r))=> ab_r; last first.
    rewrite asboolF //; split; first by move=> _ [j _ <-].
    by move=> d /(_ 0%E) -> //; exists 0%N.
  rewrite asboolT //; split.
    move=> _ [j _ <-].
    by apply: (measure_mono (measure_slice r)); exact: subIsetl.
  move=> d upper_d.
  rewrite /allard_local_total_first_variation.
  apply: (extended_real_supremum_least (measure_family_supremum_specification _ _ B)).
  move=> _ [D [[compact_D D_W] ->]].
  have [j D_j] := Cs_cover D compact_D D_W.
  rewrite /measure_restrict.
  rewrite -(allard_local_total_first_variationE (slice_superlevel_local r) compact_D D_W);
    last by move=> x [].
  apply: le_trans (upper_d _ (ex_intro2 _ _ j Logic.I erefl)).
  apply: (measure_mono (measure_slice r))=> x [Dx Bx]; split=> //.
  exact: D_j (interior_subset Dx).
move=> j; rewrite fineK //.
have eqF : measure_upper_integral L1 (total (F j)) =
    msui L1 `]a, b[ (total (fun r : R => variation (slice r) (B `&` interior (Cs j)))).
  by rewrite slice_subset_total.
rewrite eqF.
have [compact_j j_W] := Cs_W j.
have borel_Bj : borel_set (B `&` interior (Cs j)).
  rewrite -[interior (Cs j)]setCK -setDE.
  apply: borel_set_difference=> //; apply: closed_borel_set.
  exact: open_closedC (@open_interior _ (Cs j)).
apply: le_trans ((slice_core compact_j j_W).2 _ borel_Bj (@subIsetr _ _ _)) _.
apply: leeD.
  rewrite !slice_subset_real; apply: (slice_subset_upper_le2 measure_ambient).
  apply: (measure_almost_everywhere_mono measure_ambient _
    (measure_almost_everywhere_true measure_ambient))=> z _ /=.
  case: (pselect (band (B `&` interior (Cs j)) z))=> bz.
    by rewrite (asboolT bz) asboolT // ; case: bz=> [[Bz _] abz].
  rewrite (asboolF bz).
  case: (pselect ((pi @^-1` (B `&` [set x | (a < f x < b)%R])) z))=> bz'.
    by rewrite (asboolT bz') lee_fin; exact: inner_norm_nonnegative.
  by rewrite (asboolF bz').
apply: (slice_subset_upper_le hL).
apply: (measure_almost_everywhere_mono hL _ (measure_almost_everywhere_true hL))=> r _ _.
apply: (measure_mono (allard_local_total_first_variation_is_measure is_V)).
by move=> x [[Bx _] rx].
Qed.

End SliceCore.

End SliceVariation.

(** Source for [allard_4_10_2]: Allard (1972), 4.10(2), p. 441, with the
    proof on p. 442; blueprint al:4.10(2). For L^1 almost all r ∈ ]a, b[,
    ‖δ(V ⌞ {(x, S) : r < f(x)})‖ is finite on the compact subsets of W,
    and for every Borel set B ⊆ W,
      ∫^*_a^b ‖δ(V ⌞ {r < f})‖(B) dL^1 r
        ≤ ∫_{B ∩ {a < f < b}} |S(grad f(x))| dV(x, S)
          + ∫^*_a^b ‖δV‖(B ∩ {x : r < f(x)}) dL^1 r. *)
Theorem allard_4_10_2 (R : realType) (n k : nat) : allard_4_10_2_statement R n k.
Proof.
move=> W V a b f O Df gradf open_W is_V ambient variation finite_V ab continuous_f
  open_O O_W level_O class_f diff_f grad_f slice_variation.
exact: (@slice_main R n k W V a b f O Df gradf open_W is_V finite_V ab continuous_f
  open_O O_W level_O class_f diff_f grad_f).
Qed.
