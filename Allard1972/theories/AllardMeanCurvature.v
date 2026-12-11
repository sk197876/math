(** Allard (1972), 4.3(4)–(5), printed p. 435, for M = U = R^n; blueprint
    al:4.3. Suppose ‖δV‖ is a Radon measure and η is a ‖δV‖ measurable
    field with |η| ≤ 1, as in 4.3(2). The generalised mean curvature
    h(V; x) = −(‖δV‖ / ‖V‖(x)) η(x) is ‖V‖ measurable
    ([allard_4_3_4]); clause 4.3(4), h(V; x) ∈ Tan(M, x), is void for
    M = R^n. For a Borel field g with ∫ |g| d‖δV‖ < ∞,
    ∫ g • η d‖δV‖ = −∫ g • h(V; ·) d‖V‖ + ∫ g • η d‖δV‖_sing
    ([allard_4_3_5]), where ‖δV‖_sing is ‖δV‖ restricted to
    {x : ‖δV‖ / ‖V‖(x) = ∞}. The proof combines the decomposition
    4.3(3), the density of the absolutely continuous part (Federer 2.9.7,
    p. 156) and the integration formula of Federer 2.4.10, p. 85; Borel
    representatives (Federer 2.3.6, p. 77) carry ‖δV‖ measurable functions
    to ‖V‖ measurable ones off a set where ‖δV‖ / ‖V‖ vanishes. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric FiniteCoordinates Bilinear InnerProductUP MeasureUP
  MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureRestrictionSupport BorelRegularMeasureUP RadonBorelRegularity
  RadonMeasureUP TopologicalBorel MetricClosedBalls EuclideanClosedBallCompact
  CenteredBallRelations MeasureDerivationContext CenteredMeasureDecomposition
  CenteredRatioInfinity NullBallLocus AbsoluteContinuousPart PartialFunctionUP
  PartialFunctionBasic ExtendedRealOrderTopology MeasurableFunctionUP
  MeasureIntegralUP SummableRealFunctionUP MeasureIntegralGraphEquivalence
  MeasureIntegralAlmostEquality MeasureIntegralSplitting
  CurrentOpenTraceIntegral PartialZeroExtension PartialDensityProduct
  PartialExtendedOrderLoci MeasureChangeOfDensity DerivateDensitySpecification
  DensityNullWeightChange LusinBorelVersion RealLineSeparability
  RadonCompactCoverCountablyMeasurable BorelFunctionUP BorelFunctionBasic
  SobolevTaylorMeasurability MeasurableAlmostModification
  RealTotalMeasurabilityProjection MeasurableRealEmbedding
  ScalarRemainderMeasurability FiniteInnerPairingMeasurable
  MeasurableEuclideanCoordinates InnerNormInequalities SummableRealArithmetic
  VectorDaniellPairingMeasurability ExtendedRealPartial RealMetricBackground
  MeasureFiniteClosure.
From Allard Require Import AllardGrassmann AllardVarifolds
  AllardFirstVariationFunctional AllardFirstVariationDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MeanCurvature.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation Bn := (@euclidean_inner_product R n).
Local Notation NX := (inner_norm hBn).
Local Notation RnM := (inner_metric_space hBn).
Local Notation RL := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation CB := (@centered_closed_ball_relation R RnM).
Local Notation rt := (@real_total_integrand R RnM).

(** Source for [coordinate_inner]: Federer 1.7.1, p. 25: the j-th
    coordinate of v is e_j • v. Supporting lemma. *)
Lemma coordinate_inner (j : 'I_n) (v : Rn) :
  Bn (@coordinate_basis R n j) v = v j.
Proof.
rewrite /euclidean_inner_product (bigD1 j) //= ffunE eqxx mul1r big1 ?addr0 //.
by move=> i hi; rewrite ffunE (negbTE hi) mul0r.
Qed.

(** Source for [real_total_measurableP]: Federer 2.3.2, p. 73: a real
    function is measurable as an extended real valued function if and only
    if it is measurable as a real valued one. Supporting lemma. *)
Lemma real_total_measurableP (mu : set RnM -> \bar R) (f : RnM -> R) :
  is_measure mu ->
  is_measure_measurable_function mu (rt f) <->
  is_measure_measurable_function mu (partial_function_total (f : RnM -> RL)).
Proof.
move=> hm; split; first exact: real_total_measurability_projection.
move=> hf; have he := measurable_total_real_embedding hm hf.
apply: (measurable_function_almost_equal hm he).
rewrite /measure_almost_equal /measure_almost_everywhere.
have -> : ~` partial_function_agreement
    (partial_function_total (fun x => ((f x)%:E : extended_real_line R)))
    (rt f) = set0.
  apply/seteqP; split=> x // hx; apply: hx; exists (f x)%:E; split=> //.
  exact/real_total_integrand_graph.
exact: measure_empty hm.
Qed.

(** Source for [first_variation_density_value]: Allard 4.3, p. 435: the
    real value of ‖δV‖ / ‖V‖ at x where it is a real number, and 0
    elsewhere. Definition. *)
Definition first_variation_density_value (V : set GB -> \bar R) (x : RnM) : R :=
  if pselect (exists q : R,
      partial_function_graph (first_variation_density V) x q%:E) is left h
  then projT1 (cid h) else 0.

(** Source for [first_variation_density_valueE]: Allard 4.3, p. 435.
    Supporting lemma. *)
Lemma first_variation_density_valueE (V : set GB -> \bar R) (x : RnM) (q : R) :
  partial_function_graph (first_variation_density V) x q%:E ->
  first_variation_density_value V x = q.
Proof.
move=> hq; rewrite /first_variation_density_value.
case: pselect=> [h|h]; last by exfalso; apply: h; exists q.
case: (cid h)=> p hp /=.
by have [] := partial_function_single_valued hp hq.
Qed.

(** Source for [generalised_mean_curvature]: Allard 4.3, p. 435: the
    generalised mean curvature h(V; x) = −(‖δV‖ / ‖V‖(x)) η(V; x).
    Definition. *)
Definition generalised_mean_curvature (V : set GB -> \bar R) (eta : Rn -> Rn)
    (x : RnM) : Rn :=
  (- first_variation_density_value V x) *: eta x.

(** Source for [singular_first_variation]: Allard 4.3, p. 435:
    ‖δV‖_sing = ‖δV‖ restricted to {x : ‖δV‖ / ‖V‖(x) = ∞}. Definition. *)
Definition singular_first_variation (V : set GB -> \bar R) :
  set RnM -> \bar R :=
  measure_restrict (total_first_variation V)
    [set x | partial_function_graph (first_variation_density V) x +oo%E].

Section Radon.
Variable V : set GB -> \bar R.
Hypothesis hV : is_varifold V.
Hypothesis hdr : is_radon_measure (total_first_variation V).

Local Notation phi := (varifold_weight V).
Local Notation psi := (total_first_variation V).
Local Notation D := (first_variation_density V).
Local Notation Dv := (first_variation_density_value V).
Local Notation W := [set x | partial_function_graph D x +oo%E].

Let hWm : is_measure phi := (allard_3_1 hV).1.
Let hWr : is_radon_measure phi := (allard_3_1 hV).2.
Let hctx : is_measure_derivation_context phi CB :=
  radon_derivation_context hWm hWr.
Let hWd : is_derivation_measure phi := radon_derivation_measure hWm hWr.
Let hpm : is_measure psi := total_first_variation_is_measure hV.
Let hpsi : is_derivation_measure psi := radon_derivation_measure hpm hdr.
Let hpB (B : set RnM) (hB : borel_set B) : measure_measurable psi B :=
  borel_regular_borel_measurable hpm (radon_borel_regular hpm hdr) hB.
Let hWB (B : set RnM) (hB : borel_set B) : measure_measurable phi B :=
  borel_regular_borel_measurable hWm (radon_borel_regular hWm hWr) hB.

(** Source for [singular_set_borel]: Allard 4.3(3), p. 435, with Federer
    2.9.15, p. 160: {x : ‖δV‖ / ‖V‖(x) = ∞} is a Borel set, and ‖δV‖
    restricted to its complement is the part of ‖δV‖ absolutely continuous
    with respect to ‖V‖. Supporting lemma. *)
Lemma singular_set_borel :
  borel_set W /\
  measure_restrict psi (~` W) = measure_continuous_part psi phi.
Proof.
have [hWb [hPo hcp]] := federer_2_9_15 hctx hpsi
  (euclidean_centered_density_geometry phi).
have hWset : W = measure_infinite_centered_density_points psi phi.
  apply/seteqP; split=> x hx.
  - exact: (@infinite_centered_density_derivate R RnM phi psi x hWd).2 hx.
  - exact: (@infinite_centered_density_derivate R RnM phi psi x hWd).1 hx.
rewrite -hWset in hWb hcp; split=> //.
rewrite hcp; apply: funext=> A; rewrite /measure_restrict.
set P := measure_null_ball_points phi.
have hPm := hpB (open_borel_set hPo).
rewrite (hPm (~` W `&` A)).
have h0 : psi (~` W `&` A `&` P) = 0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative hpm) andbT.
  rewrite -(allard_4_3_3_null_balls hV).
  by apply: (measure_mono hpm)=> x [_ hx].
rewrite h0 add0e; congr psi; apply/seteqP; split=> x.
- by move=> [[hw ha] hp]; split=> // -[h|h]; [exact: hw h | exact: hp h].
- move=> [hn ha]; split; first by split=> // hw; apply: hn; left.
  by move=> hp; apply: hn; right.
Qed.

(** Source for [continuous_part_almost]: Federer 2.9.2, p. 153: a ‖δV‖
    null set is null for the absolutely continuous part. Supporting lemma. *)
Lemma continuous_part_almost (S : set RnM) :
  measure_almost_everywhere psi S ->
  measure_almost_everywhere (measure_restrict psi (~` W)) S.
Proof.
move=> hS; rewrite /measure_almost_everywhere /measure_restrict.
apply/eqP; rewrite eq_le (measure_nonnegative hpm) andbT -hS.
by apply: (measure_mono hpm)=> x [].
Qed.

(** Source for [first_variation_density_value_ae]: Allard 4.3, p. 435, by
    4.3(3): for ‖V‖ almost all x, ‖δV‖ / ‖V‖(x) is the nonnegative real
    number [Dv x]. Supporting lemma. *)
Lemma first_variation_density_value_ae :
  measure_almost_everywhere phi
    [set x | (0 <= Dv x)%R /\ partial_function_graph D x (Dv x)%:E].
Proof.
apply: (measure_almost_everywhere_mono hWm _ (allard_4_3_3_finite hV hdr)).
move=> x [q [hq hg _ _]].
by rewrite /= (first_variation_density_valueE hg).
Qed.

(** Source for [first_variation_density_nonnegative]: Allard 4.3, p. 435:
    ‖δV‖ / ‖V‖ is nonnegative ‖V‖ almost everywhere. Supporting lemma. *)
Lemma first_variation_density_nonnegative :
  measure_almost_everywhere phi (partial_extended_nonnegative_locus D).
Proof.
apply: (measure_almost_everywhere_mono hWm _ first_variation_density_value_ae).
by move=> x [h0 hg]; exists (Dv x)%:E; split=> //; rewrite lee_fin.
Qed.

(** Source for [first_variation_density_value_measurable]: Allard 4.3,
    p. 435, by 4.3(3) and Federer 2.3.2, p. 73: [Dv] is ‖V‖ measurable.
    Supporting lemma. *)
Lemma first_variation_density_value_measurable :
  is_measure_measurable_function phi (partial_function_total (Dv : RnM -> RL)).
Proof.
apply/(real_total_measurableP _ hWm).
apply: (measurable_function_almost_equal hWm (allard_4_3_3_measurable hV hdr)).
apply: (measure_almost_everywhere_mono hWm _ first_variation_density_value_ae).
move=> x [_ hg]; exists (Dv x)%:E; split=> //.
exact/real_total_integrand_graph.
Qed.

(** Source for [first_variation_borel_version]: Federer 2.3.6, p. 77, and
    3.2.6, pp. 245–246: a ‖δV‖ measurable real function f agrees ‖δV‖
    almost everywhere with a Borel function F, and then
    (‖δV‖ / ‖V‖) f = (‖δV‖ / ‖V‖) F at ‖V‖ almost all points.
    Supporting lemma. *)
Lemma first_variation_borel_version (f : RnM -> R) :
  is_measure_measurable_function psi (partial_function_total (f : RnM -> RL)) ->
  exists F : RnM -> R,
    [/\ is_measure_measurable_function phi
      (partial_function_total (F : RnM -> RL)),
      measure_almost_everywhere psi [set x | f x = F x] &
      measure_almost_everywhere phi [set x | Dv x * f x = Dv x * F x]].
Proof.
move=> hf.
have [Q [hQc hQd]] := real_line_countable_dense R.
pose C (j : nat) : set RnM := metric_closed_ball (0 : RnM) j%:R.
have hC j : compact (C j).
  exact: euclidean_closed_metric_ball_compact.
have hCover : setT `<=` \bigcup_j C j.
  move=> x _; exists (Num.truncn (mdist (0 : RnM) x)).+1=> //.
  rewrite /C /metric_closed_ball /=; apply: ltW.
  by rewrite truncnS_gt.
have hcnt := @radon_compact_cover_countably_measurable R RnM psi hpm hdr
  C hC hCover.
have [F [hFb hFae]] := @lusin_borel_version_radon R RnM RL psi hpm hdr Q
  (partial_function_total (f : RnM -> RL)) 0 hQc hQd hf hcnt.
have hpae : measure_almost_everywhere psi [set x | f x = F x].
  apply: (measure_almost_everywhere_mono hpm _ hFae).
  by move=> x [y [/= -> ->]].
exists F; split=> //.
- exact: (sobolev_borel_total_measurable hWm hWB hFb).
- have [_ hcpW] := singular_set_borel.
  have hdens := derivate_continuous_part_density_specification hctx hpsi.
  rewrite -hcpW in hdens.
  have hchange := density_null_real_weight_change hWm hdens
    (allard_4_3_3_measurable hV hdr) first_variation_density_nonnegative
    (continuous_part_almost hpae).
  have hboth := measure_almost_everywhere_and hWm hchange
    first_variation_density_value_ae.
  apply: (measure_almost_everywhere_mono hWm _ hboth)=> x [[z [h1 h2]] [_ hg]].
  move/partial_density_product_graph: h1=> [a1 [b1 [ha1 [hb1 e1]]]].
  move/partial_density_product_graph: h2=> [a2 [b2 [ha2 [hb2 e2]]]].
  have eb1 := partial_function_single_valued hb1 hg.
  have eb2 := partial_function_single_valued hb2 hg.
  move: ha1 ha2 => /= ha1 ha2.
  rewrite -ha1 eb1 in e1; rewrite -ha2 eb2 in e2.
  have : ((f x * Dv x)%:E : \bar R) = (F x * Dv x)%:E by rewrite !EFinM e1 e2.
  by move=> [e]; rewrite /= mulrC e mulrC.
Qed.

(** Source for [eta_measurable_vector]: Federer 2.3.2, p. 73: a field
    whose coordinates are ‖δV‖ measurable is ‖δV‖ measurable as an R^n
    valued function. Supporting lemma. *)
Lemma eta_measurable_vector (eta : Rn -> Rn) :
  (forall v : Rn, is_measure_measurable_function psi
    (rt (fun x : RnM => Bn v (eta x)))) ->
  is_measure_measurable_function psi
    (partial_function_total (eta : RnM -> RnM)).
Proof.
move=> heta.
have hdom : measure_almost_everywhere psi
    (partial_function_domain (partial_function_total (eta : RnM -> RnM))).
  rewrite partial_function_total_domain; exact: measure_almost_everywhere_true.
apply/(measurable_euclidean_coordinate_criterion hpm hdom)=> j.
have hj := (real_total_measurableP _ hpm).1 (heta (@coordinate_basis R n j)).
apply: (measurable_function_almost_equal hpm hj).
rewrite /measure_almost_equal.
apply: (measure_almost_everywhere_mono hpm _
  (measure_almost_everywhere_true hpm)).
move=> x _; exists (eta x j); split; first by rewrite /= coordinate_inner.
by exists (eta x).
Qed.

Section Field.
Variable eta : Rn -> Rn.
Hypothesis heta_bound : forall x, NX (eta x) <= 1.
Hypothesis heta_measurable : forall v : Rn, is_measure_measurable_function psi
  (rt (fun x : RnM => Bn v (eta x))).

Local Notation h := (generalised_mean_curvature V eta).

(** Source for [mean_curvature_inner]: Allard 4.3, p. 435:
    v • h(V; x) = −(‖δV‖ / ‖V‖(x)) (v • η(x)). Supporting lemma. *)
Lemma mean_curvature_inner (v : Rn) (x : RnM) :
  Bn v (h x) = - (Dv x * Bn v (eta x)).
Proof.
rewrite /generalised_mean_curvature.
by rewrite (bilZr (inner_bilinear hBn)) -mulNr.
Qed.

(** Source for [allard_4_3_4]: Allard 4.3(4), p. 435, for M = R^n: the
    generalised mean curvature h(V; ·) is ‖V‖ measurable, that is
    [x ↦ v • h(V; x)] is ‖V‖ measurable for every v ∈ R^n. The tangency
    clause h(V; x) ∈ Tan(M, x) is void. Direct formalisation. *)
Theorem allard_4_3_4 (v : Rn) :
  is_measure_measurable_function phi (rt (fun x : RnM => Bn v (h x))).
Proof.
have hf := (real_total_measurableP _ hpm).1 (heta_measurable v).
have [F [hF _ hagree]] := first_variation_borel_version hf.
have hzero : is_measure_measurable_function phi
    (partial_function_total (fun _ : RnM => (0 : RL))).
  apply: (sobolev_borel_total_measurable hWm hWB).
  apply: continuous_borel_function; exact: cst_continuous.
have hDF := measurable_total_real_multiply hWm
  first_variation_density_value_measurable hF.
have hneg := measurable_total_real_subtract hWm hzero hDF.
apply/(real_total_measurableP _ hWm).
apply: (measurable_function_almost_equal hWm hneg).
apply: (measure_almost_everywhere_mono hWm _ hagree)=> x hx.
exists (Bn v (h x)); split=> //=.
by rewrite mean_curvature_inner hx sub0r.
Qed.

(** Source for [allard_4_3_5]: Allard 4.3(5), p. 435, for M = R^n: if g
    is a Borel field with ∫ |g| d‖δV‖ = c < ∞, then the integrals
    a = ∫ g • η d‖δV‖, b = ∫ g • h(V; ·) d‖V‖ and
    s = ∫ g • η d‖δV‖_sing exist as real numbers and a = −b + s. By 4.3(2),
    a = δV(g) for test fields g. Direct formalisation. *)
Theorem allard_4_3_5 (g : Rn -> Rn) (c : R) :
  is_borel_function (g : RnM -> RnM) ->
  is_measure_integral psi (rt (fun x : RnM => NX (g x))) c%:E ->
  exists a b s : R,
    [/\ is_measure_integral psi (rt (fun x : RnM => Bn (g x) (eta x))) a%:E,
      is_measure_integral phi (rt (fun x : RnM => Bn (g x) (h x))) b%:E,
      is_measure_integral (singular_first_variation V)
        (rt (fun x : RnM => Bn (g x) (eta x))) s%:E &
      a = - b + s].
Proof.
move=> hgB hc.
pose f (x : RnM) := Bn (g x) (eta x).
have hg : is_measure_measurable_function psi
    (partial_function_total (g : RnM -> RnM)).
  exact: (@sobolev_borel_total_measurable R RnM RnM psi hpm hpB g hgB).
have hf : is_measure_measurable_function psi
    (partial_function_total (f : RnM -> RL)).
  exact: (@finite_inner_total_pairing_measurable R RnM Rn Bn hBn n
    (@coordinate_basis R n) (@coordinate_basisP R n) psi hpm g eta hg
    (eta_measurable_vector heta_measurable)).
have hfr := (real_total_measurableP _ hpm).2 hf.
have hbound x : `|f x| <= NX (g x).
  apply: le_trans (inner_cauchy hBn (g x) (eta x)) _.
  rewrite -[X in _ <= X]mulr1; apply: ler_wpM2l; last exact: heta_bound.
  exact: inner_norm_nonnegative.
have [a [ha _]] := real_total_dominated_integral hpm hfr hc hbound.
have [hWb hcpW] := singular_set_borel.
have hWm' := hpB hWb.
have [b' [c' [hb' [hc' hadd]]]] :=
  (@measure_integral_measurable_split R RnM psi hpm W (rt f) a%:E hWm').1 ha.
have hzext (S : set RnM) a' :
    measure_measurable psi S ->
    is_measure_integral psi
      (partial_function_zero_extension (0 : extended_real_line R) S
        (rt f)) a' ->
    is_measure_integral (measure_restrict psi S) (rt f) a'.
  move=> hS hi.
  have h1 := (@restricted_subset_integral_inside_iff R RnM psi hpm S S (rt f)
    a' hS (@subset_refl _ S)).2 hi.
  apply: (measure_integral_almost_equal (measure_restrict_is_measure hpm S) h1).
  rewrite /measure_almost_equal /measure_almost_everywhere.
  apply: measure_restrict_outside_null=> // x hx hs; apply: hx.
  exists (f x)%:E; split; last exact/real_total_integrand_graph.
  apply/(partial_function_zero_extension_on _ _ _ hs).
  exact/real_total_integrand_graph.
have hs := hzext W b' hWm' hb'.
have hcont := hzext (~` W) c' (measure_measurable_complement hWm') hc'.
have [F [hF hpae hphiae]] := first_variation_borel_version hf.
have hcontF : is_measure_integral (measure_restrict psi (~` W)) (rt F) c'.
  apply: (measure_integral_almost_equal
    (measure_restrict_is_measure hpm _) hcont).
  apply: (measure_almost_everywhere_mono (measure_restrict_is_measure hpm _) _
    (continuous_part_almost hpae))=> x hx.
  by exists (f x)%:E; split; apply/real_total_integrand_graph; rewrite // hx.
rewrite hcpW in hcontF.
have hdens := derivate_continuous_part_density_specification hctx hpsi.
have hFr := (real_total_measurableP _ hWm).2 hF.
have hprod := (@measure_density_integral_iff R RnM phi
  (measure_continuous_part psi phi) hWm D (rt F) hdens
  (allard_4_3_3_measurable hV hdr) first_variation_density_nonnegative
  hFr c').1 hcontF.
have hmc : is_measure_integral phi (rt (fun x : RnM => - Bn (g x) (h x))) c'.
  apply: (measure_integral_almost_equal hWm hprod).
  have hboth := measure_almost_everywhere_and hWm hphiae
    first_variation_density_value_ae.
  apply: (measure_almost_everywhere_mono hWm _ hboth)=> x [hx [_ hgr]].
  exists (F x * Dv x)%:E; split.
  - apply/partial_density_product_graph.
    exists (F x)%:E, (Dv x)%:E; split; first exact/real_total_integrand_graph.
    by split=> //; rewrite EFinM.
  - apply/real_total_integrand_graph.
    by rewrite mean_curvature_inner opprK -/(f x) hx mulrC.
move: hadd; rewrite /extended_add; case: ifP=> // _ [e].
have : (b' + c')%E \is a fin_num by rewrite e.
rewrite fin_numD=> /andP [hb'f hc'f].
rewrite -(fineK hb'f) -(fineK hc'f) in hs hmc e.
have hmb := real_total_integral_scale hWm (-1) hmc.
exists a, (- fine c'), (fine b'); split=> //.
- rewrite -mulN1r; apply: (measure_integral_graph_equivalent _ hmb)=> x y.
  rewrite !real_total_integrand_graph.
  by rewrite mulN1r opprK.
move: e; rewrite -EFinD=> -[<-].
by rewrite opprK addrC.
Qed.

End Field.
End Radon.
End MeanCurvature.
