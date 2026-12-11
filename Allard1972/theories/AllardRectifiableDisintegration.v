(** Allard (1972), 3.5(1)(a), printed p. 432, for M = U = R^n and k ≤ n:
    V ∈ RV_k(R^n) if and only if, for ‖V‖ almost all a,
    0 < Θ^k(‖V‖, a) < ∞, Tan^k(‖V‖, a) ∈ G(n, k), and the limit V^{(a)}(β)
    of Allard 3.3 exists and equals β(Tan^k(‖V‖, a)) for β ∈ K(G(n, k))
    ([allard_3_5_1_a]). The clause on V^{(a)} in the “only if” half
    ([allard_3_5_1_a_disintegration]) rests on the means of bounded Borel
    functions over B(x, r) with respect to a Radon measure
    ([allard_ball_mean_limit]; Federer 2.9.8, p. 156, with the centred
    closed balls as Vitali relation, Federer 2.8.18, p. 152). The “if” half
    ([allard_3_5_1_a_if]) uses 2.8(5), Federer 2.3.3, p. 72, and the
    integral formula of 3.3, which identifies V with the image of ‖V‖ under
    [x ↦ (x, t(x))] ([allard_disintegration_pushforward]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality functions reals constructive_ereal topology normedtype lra.
From Federer Require Import EuclideanInnerProduct InnerMetric PartialFunctionUP
  PartialZeroExtension MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction BorelRegularMeasureUP TopologicalBorel BorelFunctionUP
  MetricClosedBalls FiniteEuclideanDerivationContext CenteredBallRelations
  CoveringFamilyLaws MeasurableFunctionUP MeasureIntegralUP
  SummableRealFunctionUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence
  LocalAbsoluteIntegrability FiniteBoundedRealDifferentiation
  CoveringBallIntegralQuotientLimit RestrictedIntegralIdentity BVCurveMeasurable
  CoveringRelationLimits MeasureMeanFunction MeasureStepIntegralIdentification
  RealMetricBackground PartialFunctionPrecomposition BorelFunctionBasic
  MeasurePushforward PushforwardIntegral MeasureIntegralUniqueness
  RadonMeasureUP RadonBorelRegularity CompactSupportFunctionUP
  CompactSupportUniformBound BorelGraphs CountableLocalFiniteMetricRadon
  EuclideanClosedBallCompact MeasureIntegralAlmostEquality MeasureDensityUP
  MeasureDensity MeasureDensityTransfer MeasureDensityBounds
  DensityMeasurableAlmostCover DensityCellBounds MeasureUpperIntegralMonotone
  NonnegativeSum MeasureFiniteClosure MeasureCountableClosure
  MeasurableTotalPiecewise MeasurableTotalBasic MetricUpperDensityBorel
  MetricDensities CountableOrderIntervals ExtendedRealOrderTopology
  WeightedCharacteristicExpansionUP WeightedCharacteristicExpansion
  PositiveVanishingWeightsSealed CharacteristicFunctionUP RectifiableSetUP
  CountablyMeasureRectifiableOperations HausdorffMeasure
  MeasureApproximateTangentUP Hom GrassmannAbbreviations HilbertFormCompactness
  NormMetric DensityCharacteristicIntegral PartialFunctionBasic
  NonnegativeSumSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardTangentMeasurability AllardWeakTopology AllardRadonMeasures
  AllardRectifiableSum AllardRectifiableIntegral AllardRectifiableTangent
  AllardRectifiableVarifolds AllardRectifiableStructure AllardCountableDense
  AllardRectifiabilityCriterion AllardWeightDerivative AllardDisintegration.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BallMeans.
Variable R : realType.
Variable n : nat.
Local Notation RnM := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation cball j := (metric_closed_ball (0 : RnM) j%:R).
Local Notation cb x r := (metric_closed_ball (x : RnM) r).

Variable W : set RnM -> \bar R.
Hypotheses (hWm : is_measure W) (hWb : is_borel_regular_measure W)
  (hWfin : forall K : set RnM, compact K -> (W K < +oo)%E).

(** Source for [allard_ball_mean_limit]: Federer 2.8.18, p. 152, and 2.9.8,
    p. 156, as used in the proof of Allard 3.5(1), p. 432: if f is a bounded
    Borel function on R^n, then for W almost all x the mean of f over
    B(x, r) with respect to W tends to f(x) as r → 0+. The means are taken
    with respect to the finite measure W ⌞ B(0, j + 1) for x ∈ B(0, j) and
    r < 1, and W(B(x, r)) > 0 for r > 0 at W almost all x
    ([allard_weight_positive_balls]). Supporting lemma. *)
Lemma allard_ball_mean_limit (f : RnM -> R) (M : R) :
  is_borel_function (f : RnM -> real_line_metric R) ->
    (forall x, `|f x| <= M) ->
  measure_almost_everywhere W [set x | forall e, 0 < e -> exists d, 0 < d /\
    forall r, 0 < r < d -> exists J : R,
      is_measure_integral W
        (real_total_integrand
          (fun y => if `[< cb x r y >] then f y else 0)) J%:E /\
      `|J / fine (W (cb x r)) - f x| <= e].
Proof.
move=> hf hM.
have hpos := allard_weight_positive_balls hWm hWb hWfin.
apply: allard_ae_balls=> // j.
have [hlm hlb hlf hCm] := allard_ball_measure_facts hWm hWb hWfin j.+1.
pose C := cball j.+1.
pose lam := measure_restrict W C.
have hctx := @finite_euclidean_centered_derivation_context R n lam hlm hlb hlf.
have hfm : is_measure_measurable_function lam (real_total_integrand f).
  exact: (measurable_partial_real_embedding hlm
    (borel_map_measure_measurable hlm hlb hf)).
have hdiff := finite_bounded_real_differentiation hctx hlf hfm hM.
have hloc := finite_bounded_real_locally_absolutely_integrable hlm hlf hfm hM.
pose A := partial_function_agreement (covering_relation_limit
  (@centered_closed_ball_relation R RnM)
  (measure_mean_function lam (real_total_integrand f)))
    (real_total_integrand f).
have hA : measure_almost_everywhere W [set x | C x -> A x].
  have hd : W (C `&` ~` A) = 0%E := hdiff.
  rewrite /measure_almost_everywhere.
  apply: (measure_null_subset hWm _ hd)=> x hx.
  have hCx : C x by apply: contrapT=> hc; apply: hx=> h; exfalso; exact: hc h.
  by split=> // hAx; apply: hx.
have hQ := measure_almost_everywhere_and hWm hpos hA.
apply: (measure_almost_everywhere_mono hWm _ hQ)=> x [hxp hxa] hjx e he.
have hCx : C x := allard_closed_ball_mono hjx.
have hballm r : measure_measurable lam (cb x r).
  apply: (borel_regular_borel_measurable hlm hlb).
  exact: closed_borel_set (@metric_closed_ball_closed R RnM x r).
have hMass r : 0 < r -> exists mass : R, lam (cb x r) = mass%:E /\ 0 < mass.
  move=> hr.
  have hfin : lam (cb x r) \is a fin_num.
    rewrite ge0_fin_numE ?(measure_nonnegative hlm) //.
    exact: le_lt_trans (measure_mono hlm (subsetT _)) hlf.
  exists (fine (lam (cb x r))); split; first by rewrite fineK.
  have hm1 : 0 < Num.min r 1 by rewrite lt_min hr ltr01.
  have hsub : cb x (Num.min r 1) `<=` C `&` cb x r.
    move=> z hz; split.
    - apply: (allard_closed_ball_inside hjx _ hz).
      by rewrite ge_min lexx orbT.
    - by apply: le_trans hz _; rewrite ge_min lexx.
  rewrite -lte_fin fineK //.
  exact: lt_le_trans (hxp _ hm1) (measure_mono hWm hsub).
have hInt r : 0 < r -> exists J : R,
    is_measure_subset_integral lam (cb x r) (real_total_integrand f) J%:E.
  move=> hr.
  have [p [m [_ [_ h]]]] := locally_absolutely_integrable_part_values hlm hfm
    hloc (covering_closed_ball_bounded x (ltW hr)) (hballm r).
  by exists (p - m).
have hLim : partial_function_graph (covering_relation_limit
    (@centered_closed_ball_relation R RnM)
    (measure_mean_function lam (real_total_integrand f))) x (f x)%:E.
  have [y [hy1 hy2]] := hxa hCx.
  by move: hy2=> /real_total_integrand_graph hy; rewrite hy.
have hq := covering_ball_integral_quotient_limit hMass hInt hLim.
have [d [hd hdr]] := hq e he.
exists (Num.min d 1); split; first by rewrite lt_min hd ltr01.
move=> r /andP [hr]; rewrite lt_min=> /andP [hrd hr1].
have [J [mass [hmass [_ [hJ hlt]]]]] := hdr r hr hrd.
have hBC : cb x r `<=` C := allard_closed_ball_inside hjx (ltW hr1).
have hlB : lam (cb x r) = W (cb x r).
  by rewrite /lam /measure_restrict setIidr.
exists J; split; last by rewrite -hlB hmass /=; exact: ltW hlt.
have h3 := (@restricted_integral_zero_extension_iff R RnM W hWm C _ _ hCm).1 hJ.
apply: (measure_integral_graph_equivalent _ h3)=> y z.
rewrite !partial_function_zero_extension_graph !real_total_integrand_graph.
have [hy|hy] := pselect (cb x r y).
- rewrite (asboolT hy); split.
  + case=> [[_ [[_ ->]|[hn _]]]|[hn _]] //.
    by exfalso; apply: hn; apply: hBC.
  + by move=> <-; left; split; [exact: hBC hy|left].
- rewrite (asboolF hy); split.
  + by case=> [[_ [[hb _]|[_ ->]]]|[_ ->]] //; exfalso; exact: hy hb.
  + move=> <-; have [hc|hc] := pselect (C y).
    * by left; split=> //; right.
    * by right.
Qed.

End BallMeans.

Section GraphVarifold.
Variable R : realType.
Variables n k : nat.
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation RnM := (inner_metric_space hBn).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation KA := (@compactly_supported_continuous_functions R GA).
Local Notation KB := (@compactly_supported_continuous_functions R GB).
Local Notation cball j := (metric_closed_ball (0 : RnM) j%:R).
Local Notation g1 := (@grassmann_bundle_point R n k).

(** Source for [allard_graph_pushforward_varifold]: Federer 2.2.3, p. 61,
    2.2.14, p. 70, and 2.2.5, p. 62 (the countable criterion of 2.2.16): if
    mu is a Borel regular measure over R^n, finite on compact sets, and t is
    a Borel map into G(n, k), then the image of mu under [x ↦ (x, t(x))] is
    a varifold. Supporting lemma. *)
Lemma allard_graph_pushforward_varifold (mu : set RnM -> \bar R)
    (t : RnM -> GA) :
  is_measure mu -> is_borel_regular_measure mu ->
  (forall K : set RnM, compact K -> (mu K < +oo)%E) -> is_borel_function t ->
  is_varifold (measure_pushforward (fun x : RnM => ((x, t x) : GB)) mu).
Proof.
move=> hm hr hfin ht.
pose g (x : RnM) : GB := (x, t x).
have hg : is_borel_function g := graph_map_borel ht.
have hfst : is_borel_function g1.
  exact: continuous_borel_function (@grassmann_bundle_point_continuous R n k).
have hPm : is_measure (measure_pushforward g mu).
  exact: (@measure_pushforward_is_measure R RnM GB g mu hm).
have hPb : is_borel_regular_measure (measure_pushforward g mu).
  constructor.
  - move=> U hU; apply: pushforward_preimage_measurable.
    apply: (borel_regular_borel_measurable hm hr).
    exact: borel_function_preimage hg _ (open_borel_set hU).
  - move=> A.
    have [C [hAC [hC heq]]] := borel_regular_cover hr (g @^-1` A).
    pose Bs := [set z : GB | C z.1] `|` ~` [set z : GB | t z.1 = z.2].
    have hABs : A `<=` Bs.
      move=> z hz; case: (pselect (t z.1 = z.2))=> h3; last by right.
      left; apply: hAC; rewrite /g /= h3; by case: z hz {h3}.
    exists Bs; split; [exact: hABs|split].
    + apply: borel_setU.
      * exact: borel_function_preimage hfst _ hC.
      * apply: borel_set_complement.
        have h := @borel_function_graph R RnM GA t
          (@projection_grassmann_separable R n k) ht.
        exact h.
    + rewrite /measure_pushforward.
      apply/eqP; rewrite eq_le; apply/andP; split.
      * apply: (measure_mono hm)=> x hx; exact: hABs _ hx.
      * rewrite heq; apply: (measure_mono hm)=> x [h1|h2] //.
        by exfalso; apply: h2.
split=> //.
pose C (j : nat) : set GB := cball j `*` [set: GA].
pose U (j : nat) : set GB := [set z : GB | mdist (0 : RnM) z.1 < j%:R].
have hfinP K : compact K -> (measure_pushforward g mu K < +oo)%E.
  move=> hK.
  have hc : compact (g1 @` K).
    exact: continuous_compact (continuous_subspaceT
      (@grassmann_bundle_point_continuous R n k)) hK.
  apply: le_lt_trans (hfin _ hc).
  by apply: (measure_mono hm)=> x hx; exists (g x).
apply: (@countable_locally_finite_metric_radon R GB _ C U hPm hPb).
- exact: (@grassmann_bundle_locally_compact R n k).
- exact: hfinP.
- move=> j; apply: compact_setX.
  + exact: (@euclidean_closed_metric_ball_compact R n (0 : RnM) j%:R).
  + exact: (@projection_grassmann_compact R n k).
- by move=> z _; have [j hj] := closed_ball_cover z.1; exists j.
- move=> j; split.
  + apply: (@open_comp GB RnM g1 [set x | mdist (0 : RnM) x < j%:R]).
      by move=> z _; exact: (@grassmann_bundle_point_continuous R n k z).
    exact: metric_open_ball_open.
  + apply: le_lt_trans (hfin _
      (@euclidean_closed_metric_ball_compact R n (0 : RnM) j%:R)).
    apply: (measure_mono hm)=> x hx.
    by rewrite /metric_closed_ball /=; exact: ltW hx.
- move=> z _; exists (Num.bound (mdist (0 : RnM) z.1)) => //.
  exact: archi_boundP (mdist_ge0 _ _).
Qed.

(** Source for [allard_disintegration_pushforward]: Allard 3.3, p. 430,
    and rem:2.6(2): if t is a Borel map into G(n, k) and V^{(x)}(β) = β(t(x))
    for β ∈ K(G(n, k)) and ‖V‖ almost all x, then V is the image of ‖V‖ under
    [x ↦ (x, t(x))]. Both are Radon measures, and the integral formula of
    3.3 and Federer 2.4.18, p. 90, give them the same integrals over
    K(G_k(R^n)). Supporting lemma. *)
Lemma allard_disintegration_pushforward (V : set GB -> \bar R)
    (t : RnM -> GA) :
  is_varifold V -> is_borel_function t ->
  measure_almost_everywhere (varifold_weight V) [set x |
    forall beta, KA beta -> varifold_disintegration V x beta = beta (t x)] ->
  V = measure_pushforward (fun x : RnM => ((x, t x) : GB)) (varifold_weight V).
Proof.
move=> hV ht hae.
have [hWm hWr] := allard_3_1 hV.
have hWb := radon_borel_regular hWm hWr.
have hWfin (K : set RnM) (hK : compact K) := radon_compact_finite hWr hK.
pose g (x : RnM) : GB := (x, t x).
have [hPm hPr] := allard_graph_pushforward_varifold hWm hWb hWfin ht.
have [_ _ hint] := allard_3_3 hV.
apply: (radon_value_unique (varifold_measure hV) (varifold_radon hV) hPm hPr).
move=> alpha ha.
have h2 : is_measure_integral (varifold_weight V)
    (real_total_integrand (fun x => alpha (g x))) (radon_value V alpha)%:E.
  apply: (measure_integral_almost_equal hWm (hint alpha ha)).
  apply: (measure_almost_everywhere_mono hWm _ hae)=> x hx.
  exists (alpha (g x))%:E; split; last exact/real_total_integrand_graph.
  apply/real_total_integrand_graph.
  by rewrite /= (hx _ (allard_section_K x ha)).
have h2' : is_measure_integral (varifold_weight V)
    (partial_function_precompose g (real_total_integrand alpha))
    (radon_value V alpha)%:E.
  apply: (measure_integral_graph_equivalent _ h2)=> y z.
  by rewrite !real_total_integrand_graph.
have h3 := (@measure_pushforward_integral_iff R RnM GB (varifold_weight V) hWm
  g (real_total_integrand alpha) h2'.1 _).1 h2'.
by rewrite (radon_valueP h3).
Qed.

End GraphVarifold.

Section DisintegrationTangent.
Variable R : realType.
Variables n k : nat.
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation RnM := (inner_metric_space hBn).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation KA := (@compactly_supported_continuous_functions R GA).
Local Notation cb x r := (metric_closed_ball (x : RnM) r).
Local Notation tau mu := (@approximate_tangent_plane R n k mu).

Variable V : set GB -> \bar R.
Hypotheses (hkn : (k <= n)%N) (hV : is_rectifiable_varifold V).
Local Notation W := (varifold_weight V).

Let hVv : is_varifold V := hV.1.
Let hWm : is_measure W := (allard_3_1 hVv).1.
Let hWr : is_radon_measure W := (allard_3_1 hVv).2.
Let hWb : is_borel_regular_measure W := radon_borel_regular hWm hWr.
Let hWfin (C : set RnM) : compact C -> (W C < +oo)%E.
Proof. exact: radon_compact_finite hWr C. Qed.

(** Source for [allard_quotient_graph_mean]: Allard 3.5(1), p. 432: if V
    is the image of ‖V‖ under [x ↦ (x, t(x))] and β ∈ K(G(n, k)), then the
    quotient of Allard 3.3 for β at a and r is the mean of β ∘ t over
    B(a, r) with respect to ‖V‖ (Federer 2.4.18, p. 90). Supporting
    lemma. *)
Lemma allard_quotient_graph_mean (t : RnM -> GA) (a : RnM) (r : R)
    (g : GA -> R) (J : R) :
  V = measure_pushforward (fun x : RnM => ((x, t x) : GB)) W -> KA g ->
  is_measure_integral W (real_total_integrand
    (fun y => if `[< cb a r y >] then g (t y) else 0)) J%:E ->
  varifold_quotient V a g r = J / fine (W (cb a r)).
Proof.
move=> hpush hgK hJ.
have [c hc] := allard_lift_bound hgK.
have hex := allard_ball_integral_exists hVv a r
  (allard_lift_continuous hgK.1) hc.
pose p (x : RnM) : GB := (x, t x).
pose cut (z : GB) := if `[< cb a r z.1 >] then g z.2 else 0.
have hJ' : is_measure_integral W
    (partial_function_precompose p (real_total_integrand cut)) J%:E.
  apply: (measure_integral_graph_equivalent _ hJ)=> y z.
  by rewrite !real_total_integrand_graph.
have hVJ : is_measure_integral V (real_total_integrand cut) J%:E.
  rewrite hpush.
  exact: (@measure_pushforward_integral_iff R RnM GB W hWm p
    (real_total_integrand cut) hJ'.1 J%:E).1 hJ'.
have := measure_integral_unique hex hVJ.
by rewrite /varifold_quotient=> [[->]].
Qed.

(** Source for [allard_3_5_1_a_disintegration]: Allard 3.5(1)(a), “only
    if”, p. 432: if V ∈ RV_k(R^n) and k ≤ n, then for ‖V‖ almost all a,
    Tan^k(‖V‖, a) ∈ G(n, k), and V^{(a)}(β) exists in the sense of Allard 3.3
    and equals β(Tan^k(‖V‖, a)) for every β ∈ K(G(n, k)). V is the image of
    ‖V‖ under [x ↦ (x, t(x))] with t = Tan^k(‖V‖, ·) almost everywhere
    ([allard_3_5_1_b_pushforward]); the quotients for β are means of β ∘ t
    ([allard_quotient_graph_mean], [allard_ball_mean_limit]) for β in the
    countable dense family of new:countable_dense, and
    [allard_quotient_difference] extends the limit to all β. Direct
    formalisation. *)
Theorem allard_3_5_1_a_disintegration :
  measure_almost_everywhere W [set a | exists S : GA,
    partial_function_graph (tau W) a S /\
    forall beta, KA beta ->
      varifold_quotient V a beta r @[r --> 0^'+] --> beta S /\
      varifold_disintegration V a beta = beta S].
Proof.
have [t [ht hae hpush]] := allard_3_5_1_b_pushforward hkn hV.
have [Qd [hQc hQd]] := projection_grassmann_separable R n k.
have [l [D [hDc hDK _ hl01 happ]]] := new_countable_dense hQc hQd
  (@projection_grassmann_locally_compact R n k).
pose M g := [set a | forall e, 0 < e -> exists d, 0 < d /\
  forall r, 0 < r < d -> `|varifold_quotient V a g r - g (t a)| <= e].
have hM g : D g -> measure_almost_everywhere W (M g).
  move=> hg; have hgK := hDK g hg.
  have [c [_ hc]] := compact_support_uniform_bound hgK.
  have hgt : is_borel_function ((g \o t) : RnM -> real_line_metric R).
    exact: borel_function_composition ht (continuous_borel_function hgK.1).
  have h := allard_ball_mean_limit hWm hWb hWfin hgt (M := c)
    (fun x => hc (t x)).
  apply: (measure_almost_everywhere_mono hWm _ h)=> a ha e he.
  have [d [hd hdr]] := ha e he.
  exists d; split=> // r hr.
  have [J [hJ hle]] := hdr r hr.
  by rewrite (allard_quotient_graph_mean hpush hgK hJ).
have hZ := measure_almost_everywhere_and hWm
  (allard_weight_positive_balls hWm hWb hWfin)
  (measure_almost_everywhere_and hWm hae
    (measure_almost_everywhere_countable hWm hDc hM)).
apply: (measure_almost_everywhere_mono hWm _ hZ)=> a [hpos [[S [hS1 hS2]] hD]].
have hSa : t a = S := hS2.
exists S; split=> // beta hb.
have hlim : varifold_quotient V a beta r @[r --> 0^'+] --> beta S.
  apply: allard_radius_cvg=> e he.
  have he3 : 0 < e / 3 by rewrite divr_gt0.
  have [i hi] := allard_radius_small he3.
  have [j [g [hgD hg]]] := happ beta hb.
  have hgK := hDK _ (hgD i).
  have hdiff S' : `|beta S' - g i S'| <= e / 3.
    apply: le_trans (hg i S') _; apply: le_trans hi.
    have /andP [h0 h1] := hl01 j S'.
    by rewrite ler_piMr // invr_ge0 ler0n.
  have [d [hd hdr]] := hD _ (hgD i) _ he3.
  exists d; split=> // r hr.
  have hr0 : 0 < r by case/andP: hr.
  have h1 := hdr r hr.
  have h2 := allard_quotient_difference hVv hb hgK hdiff (hpos r hr0).
  have h3 := hdiff S.
  move: h1 h2 h3; rewrite hSa !ler_norml.
  by move=> /andP [h1 h1'] /andP [h2 h2'] /andP [h3 h3'];
    apply/andP; split; lra.
split=> //; apply: cvg_lim; first exact: Rhausdorff.
exact: hlim.
Qed.

End DisintegrationTangent.

Section RectifiableIf.
Variable R : realType.
Variables n k : nat.
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation RnM := (inner_metric_space hBn).
Local Notation NX := (inner_norm_real_norm hBn).
Local Notation RNM := (real_norm_metric_space NX).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation KA := (@compactly_supported_continuous_functions R GA).
Local Notation HK := (@hausdorff_measure R RnM k).
Local Notation tau mu := (@approximate_tangent_plane R n k mu).
Local Notation locrect E := (@is_locally_rectifiable_set R n k E).
Local Notation thf c E := (@rectifiable_sum_density_function R n c E).
Local Notation cball j := (metric_closed_ball (0 : RnM) j%:R).

(** Source for [allard_rectifiable_sum_weight]: Federer 2.4.8, p. 84, and
    2.4.10, p. 85: if θ = Σ_i c_i 1_{E_i} is a density of nu with respect
    to H^k, then nu = Σ_i c_i H^k⌞E_i on all subsets of R^n. The two
    measures agree on H^k measurable sets; for an arbitrary set A, the
    H^k measurable set ⋂_i (B_i ∪ (R^n ~ E_i)), with B_i a Borel cover of
    E_i ∩ A, and the measurable covers of Federer 2.4.10 compare them.
    Supporting lemma. *)
Lemma allard_rectifiable_sum_weight (c : nat -> R) (E : nat -> set RnM)
    (nu : set RnM -> \bar R) :
  (forall i, 0 < c i) -> (forall i, locrect (E i)) ->
  is_measure_density HK (thf c E) nu ->
  @rectifiable_sum_measure R n k c E = nu.
Proof.
move=> hc hE hn.
have [hHm hHr] := @hausdorff_measure_laws R n k.
pose mu := @rectifiable_sum_measure R n k c E.
have hp := @rectifiable_density_nonnegative R n k c E.
have hf := rectifiable_density_measurable hc hE.
have heq B : measure_measurable HK B -> nu B = mu B.
  move=> hB.
  have h1 := @measurable_density_subset_integral R RnM HK nu hHm (thf c E) B
    hn hp hf hB.
  exact: measure_integral_unique h1
    (rectifiable_density_subset_integral hc hE hB).
have hmono A C : A `<=` C -> (mu A <= mu C)%E.
  move=> hAC; apply: nonnegative_sum_mono=> i _.
  apply: lee_wpmul2l; first by rewrite lee_fin ltW.
  by apply: (measure_mono hHm)=> x [h1 h2]; split=> //; exact: hAC.
apply: funext=> A; apply/eqP; rewrite eq_le; apply/andP; split.
- case: (ltP (nu A) +oo)%E=> hA; last exact: le_trans (leey _) hA.
  apply/lee_addgt0Pr=> e he.
  have [C [hC [hAC hCe]]] := @density_measurable_almost_cover R RnM HK nu
    (thf c E) A e hHm hn hf hp hA he.
  apply: (le_trans (hmono A C hAC)); rewrite -(heq C hC); exact: ltW.
- have hcov i : exists B, (E i `&` A) `<=` B /\ borel_set B /\
      HK (E i `&` A) = HK B := borel_regular_cover hHr _.
  have [B hB] := choice hcov.
  pose D := \bigcap_(i in [set: nat]) (B i `|` ~` E i).
  have hD : measure_measurable HK D.
    apply: (measure_measurable_countable_intersection hHm (countableP _))=> i _.
    apply: (measure_measurable_union hHm).
    + exact: (borel_regular_borel_measurable hHm hHr (hB i).2.1).
    + exact: measure_measurable_complement (hE i).1.
  have hAD : A `<=` D.
    move=> x hx i _; case: (pselect (E i x))=> hi; last by right.
    by left; apply: (hB i).1.
  apply: (le_trans (measure_density_monotone hHm hn hp hAD)).
  rewrite (heq D hD); apply: nonnegative_sum_mono=> i _.
  apply: lee_wpmul2l; first by rewrite lee_fin ltW.
  rewrite (hB i).2.2; apply: (measure_mono hHm)=> x [hEx hDx].
  by case: (hDx i I)=> // h; exfalso; exact: h hEx.
Qed.

(** Source for [allard_3_5_1_a_if]: Allard 3.5(1)(a), “if”, p. 432, for
    k ≤ n: if, for ‖V‖ almost all a, 0 < Θ^k(‖V‖, a) < ∞,
    Tan^k(‖V‖, a) ∈ G(n, k), and V^{(a)}(β) = β(Tan^k(‖V‖, a)) for
    β ∈ K(G(n, k)) in the sense of Allard 3.3, then V ∈ RV_k(R^n). By 2.8(5)
    applied to ‖V‖, the density θ, equal to Θ^{*k}(‖V‖, ·) on the countably
    (H^k, k) rectifiable set P = {0 < Θ^{*k}(‖V‖, ·) < ∞} and to 0 elsewhere,
    satisfies ‖V‖ = H^k⌞θ. Federer 2.3.3 gives H^k measurable E_i ⊆ P with
    θ = Σ_i r_i 1_{E_i}, r_i > 0, and r_i H^k(E_i ∩ B(0, j)) ≤ ‖V‖ B(0, j)
    shows that E_i is locally (H^k, k) rectifiable. Then
    ‖V‖ = Σ_i r_i H^k⌞E_i ([allard_rectifiable_sum_weight]), and both V and
    Σ_i r_i v(E_i) are the image of ‖V‖ under [x ↦ (x, t(x))] for a Borel
    version t of Tan^k(‖V‖, ·) ([allard_disintegration_pushforward],
    [rectifiable_varifold_pushforward]). Direct formalisation. *)
Theorem allard_3_5_1_a_if (V : set GB -> \bar R) : (k <= n)%N ->
  is_varifold V ->
  measure_almost_everywhere (varifold_weight V) [set a |
    (exists t : R, 0 < t /\ partial_function_graph
      (@metric_density R RNM k (varifold_weight V)) a t%:E) /\
    exists S : GA, partial_function_graph (tau (varifold_weight V)) a S /\
      forall beta, KA beta ->
        varifold_quotient V a beta r @[r --> 0^'+] --> beta S] ->
  is_rectifiable_varifold V.
Proof.
move=> hkn hV hcond.
have [hWm hWr] := allard_3_1 hV.
have hWb := radon_borel_regular hWm hWr.
have hWfin (K : set RnM) (hK : compact K) := radon_compact_finite hWr hK.
have [hHm hHr] := @hausdorff_measure_laws R n k.
have hmu := allard_2_6_2_federer_to_allard hWm hWr.
pose W := varifold_weight V.
pose P0 := [set x : RnM | (0 < upper_metric_density k W x < +oo)%E].
have hae : measure_almost_everywhere W [set x |
  (0 < upper_metric_density k W x < +oo)%E /\
  exists T : GA, measure_approximate_tangent_cone NX W k x `<=`
    [set v | exists w, (set_val T : Hom (R_n R n) (R_n R n)) w = v]].
  apply: (measure_almost_everywhere_mono hWm _ hcond).
  move=> x [[t [ht hg]] [S [hS _]]]; split.
  - have hu : upper_metric_density k W x = t%:E := hg.1.
    by rewrite hu lte_fin ht ltry.
  - by exists S; move/approximate_tangent_planeE: hS=> ->.
have hP0 : is_countably_measure_m_rectifiable HK k P0 :=
  allard_2_8_5_b hmu hkn hae.
have hdens := allard_2_8_5_c hmu hkn hae.
have hloc := allard_density_locus hmu hkn hae.
have hinf := allard_infinite_density_null k hmu.
pose th (x : RnM) : extended_real_line R :=
  if pselect (P0 x) then upper_metric_density k W x else 0.
have hth0 x : (0 <= th x)%E.
  rewrite /th; case: pselect=> [hx|_] //.
  by have /andP [h _] := hx; exact: ltW.
have hP0b : borel_set P0.
  have hU : open [set z : extended_real_line R | (0 < z < +oo)%E].
    have -> : [set z : extended_real_line R | (0 < z < +oo)%E] =
        [set z | (0 < z)%E] `&` [set z | (z < +oo)%E].
      apply/seteqP; split=> z.
      - by move=> /andP [h1 h2].
      - by move=> [h1 h2]; apply/andP.
    apply: openI; [exact: order_strict_upper_ray_open|].
    exact: order_strict_lower_ray_open.
  exact: borel_function_preimage (metric_upper_density_borel k hWm) _
    (open_borel_set hU).
have hthm : is_measure_measurable_function HK (partial_function_total th).
  apply: (measurable_total_piecewise hHm).
  - exact: (borel_regular_borel_measurable hHm hHr hP0b).
  - exact: (borel_map_measure_measurable hHm hHr
      (metric_upper_density_borel k hWm)).
  - exact: measurable_total_constant.
have hThe : measure_almost_equal HK (@metric_density R RnM k W)
    (partial_function_total th).
  have hfin' : measure_almost_everywhere HK
      [set x | upper_metric_density k W x != +oo%E].
    rewrite /measure_almost_everywhere.
    apply: (measure_null_subset hHm _ hinf)=> x hx /=.
    by apply/eqP; apply: contrapT=> h; apply: hx; exact/negP.
  apply: (measure_almost_everywhere_mono hHm _
    (measure_almost_everywhere_and hHm hloc hfin'))=> x [[y [hy hy0]] hxf].
  exists y; split=> //.
  have [hu _] := hy.
  change (th x = y); rewrite /th; case: pselect=> [hp|hn]; first exact: hu.
  apply/esym/eqP; rewrite eq_le hy0 andbT -hu leNgt; apply/negP=> hpos.
  by apply: hn; apply/andP; split=> //; rewrite ltey.
have hdth : is_measure_density HK (partial_function_total th) W :=
  measure_density_almost_equal hHm hdens hThe.
have hcell S (a : R) : measure_measurable HK S -> 0 < a ->
    (forall x, S x -> (a%:E <= th x)%E) -> (a%:E * HK S <= W S)%E.
  move=> hS ha hSa.
  pose cst := partial_function_total
    (fun _ : RnM => (a%:E : extended_real_line R)).
  have hn := measure_with_density_laws HK cst.
  have [h1 _] := density_measurable_cell_bounds hHm hn hS (ltW ha) (ltW ha)
    (fun x _ => ex_intro _ a%:E (conj erefl (conj (lexx _) (lexx _)))).
  apply: le_trans h1 _.
  rewrite (hn S) (hdth S).
  apply: (measure_upper_integral_monotone hHm).
  apply: (measure_almost_everywhere_mono hHm _
    (measure_almost_everywhere_true hHm))=> x _.
  case: (pselect (S x))=> hx.
  - exists a%:E, (th x); split.
      by apply/partial_function_zero_extension_graph; left.
    split; last exact: hSa x hx.
    by apply/partial_function_zero_extension_graph; left.
  - exists 0%E, 0%E; split.
      by apply/partial_function_zero_extension_graph; right.
    split; last exact: lexx.
    by apply/partial_function_zero_extension_graph; right.
pose r := @PositiveVanishingWeights.value R.
have hr := @PositiveVanishingWeights.laws R.
have [E [g [hexp hgreedy]]] :=
  measurable_weighted_characteristic_expansion hHm hthm hth0 hr.
have hrpos i : 0 < r i := expansion_weights_positive hr i.
have hEth i x : E i x -> ((r i)%:E <= th x)%E.
  move=> hx; have := (hgreedy i x).1 hx.
  apply: le_trans; rewrite lee_fin lerDl.
  apply: sumr_ge0=> j _; apply: mulr_ge0; first exact: ltW (hrpos j).
  have hj := expansion_characteristic_laws hexp j.
  case: (pselect (E j x))=> h.
  - by rewrite (characteristic_on_set hj h).
  - by rewrite (characteristic_off_set hj h).
have hEP0 i : E i `<=` P0.
  move=> x hx; have := hEth i x hx; rewrite /th; case: pselect=> // hn h.
  have h' : ((r i)%:E <= (0%R)%:E)%E := h.
  by exfalso; move: (hrpos i); rewrite lee_fin in h'; rewrite ltNge h'.
have hE i : locrect (E i).
  split; first exact: expansion_sets_measurable hexp i.
  move=> K hK; split.
    apply: (countably_measure_rectifiable_subset _ hP0)=> x [hx _].
    exact: hEP0 i x hx.
  have [j hj] := allard_compact_origin_ball hK.
  have hBm : measure_measurable HK (E i `&` cball j).
    apply: (measure_measurable_intersection hHm
      (expansion_sets_measurable hexp i)).
    apply: (borel_regular_borel_measurable hHm hHr).
    exact: closed_borel_set (@metric_closed_ball_closed R RnM (0 : RnM) j%:R).
  have hc := hcell _ _ hBm (hrpos i) (fun x hx => hEth i x hx.1).
  have hWj : (W (E i `&` cball j) < +oo)%E.
    apply: le_lt_trans (measure_mono hWm (@subIsetr _ _ _)) _.
    exact: hWfin _ (@euclidean_closed_metric_ball_compact R n (0 : RnM) j%:R).
  have hfin : ((r i)%:E * HK (E i `&` cball j) < +oo)%E.
    exact: le_lt_trans hc hWj.
  apply: le_lt_trans (_ : HK (E i `&` K) <= HK (E i `&` cball j))%E _.
    by apply: (measure_mono hHm)=> x [h1 h2]; split=> //; exact: hj.
  move: hfin; rewrite !ltey; apply: contra=> /eqP ->.
  by rewrite muleC gt0_mulye // lte_fin.
have hthf : thf r E = partial_function_total th.
  rewrite /rectifiable_sum_density_function; congr partial_function_total.
  apply: funext=> x; rewrite -(expansion_pointwise_sum hexp x).
  rewrite /rectifiable_sum_density; apply: nonnegative_sum_ext=> i _.
  have hj := expansion_characteristic_laws hexp i.
  case: (pselect (E i x))=> h.
  - by rewrite (asboolT h) (characteristic_on_set hj h) mulr1.
  - by rewrite (asboolF h) (characteristic_off_set hj h) mulr0.
have hmuW : @rectifiable_sum_measure R n k r E = W.
  by apply: allard_rectifiable_sum_weight hrpos hE _; rewrite hthf.
have hm : is_measure (@rectifiable_sum_measure R n k r E) by rewrite hmuW.
have hrr : is_radon_measure (@rectifiable_sum_measure R n k r E).
  by rewrite hmuW.
have [S0 _] := @projection_grassmann_point R n k hkn.
have [t [ht [haet hi]]] := rectifiable_sum_tangent_borel_version hrpos hm hrr
  (rectifiable_sum_tangent_agree hrpos hE hm hrr)
  (rectifiable_sum_tangent_measurable hrpos hE hm hrr) S0.
rewrite hmuW in haet.
pose Vs (A : set GB) :=
  nonnegative_sum [set: nat] (fun i => ((r i)%:E * set_varifold (E i) A)%E).
have hVs : Vs = measure_pushforward (fun x : RnM => ((x, t x) : GB)) W.
  by rewrite -hmuW; exact: (rectifiable_varifold_pushforward
    (V := Vs) (fun A => erefl) hi).
have hVp : V = measure_pushforward (fun x : RnM => ((x, t x) : GB)) W.
  apply: (allard_disintegration_pushforward hV ht).
  apply: (measure_almost_everywhere_mono hWm _
    (measure_almost_everywhere_and hWm hcond haet)).
  move=> a [[_ [S [hS hb]]] [S' [hS1 hS2]]] beta hbeta.
  have hSS : S = S' := partial_function_single_valued hS hS1.
  have ht' : t a = S' := hS2.
  rewrite ht' -hSS; apply: cvg_lim; first exact: Rhausdorff.
  exact: hb beta hbeta.
split=> //.
exists r, E, (fun i => set_varifold (E i)); split=> //.
- by move=> i; exact: set_varifold_set_varifold (hE i).
- by move=> A; rewrite hVp -hVs.
Qed.

(** Source for [allard_3_5_1_a]: Allard 3.5(1)(a), p. 432, for k ≤ n:
    V ∈ RV_k(R^n) if and only if, for ‖V‖ almost all a,
    0 < Θ^k(‖V‖, a) < ∞, Tan^k(‖V‖, a) ∈ G(n, k), and the limit V^{(a)}(β)
    of Allard 3.3 exists and equals β(Tan^k(‖V‖, a)) for every
    β ∈ K(G(n, k)). The “only if” half combines [allard_3_5_1_a_only_if] and
    [allard_3_5_1_a_disintegration]; the “if” half is [allard_3_5_1_a_if].
    Direct formalisation. *)
Theorem allard_3_5_1_a (V : set GB -> \bar R) : (k <= n)%N -> is_varifold V ->
  is_rectifiable_varifold V <->
  measure_almost_everywhere (varifold_weight V) [set a |
    (exists t : R, 0 < t /\ partial_function_graph
      (@metric_density R RNM k (varifold_weight V)) a t%:E) /\
    exists S : GA, partial_function_graph (tau (varifold_weight V)) a S /\
      forall beta, KA beta ->
        varifold_quotient V a beta r @[r --> 0^'+] --> beta S].
Proof.
move=> hkn hV; split; last exact: allard_3_5_1_a_if hkn hV.
move=> hR; have [hWm _] := allard_3_1 hV.
apply: (measure_almost_everywhere_mono hWm _ (measure_almost_everywhere_and
  hWm (allard_3_5_1_a_only_if hR) (allard_3_5_1_a_disintegration hkn hR))).
move=> a [[hd _] [S [hS hb]]]; split=> //.
by exists S; split=> // beta hbeta; exact: (hb beta hbeta).1.
Qed.

End RectifiableIf.
