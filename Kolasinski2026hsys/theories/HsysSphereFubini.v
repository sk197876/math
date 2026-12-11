(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.6 (lem:sphere), the last step of the proof of 3.6(1):
    "Since ω(|x|) = ∫_{J ∩ {s : s > |x|}} ϱ dL^1 for x ∈ U, Fubini's
    theorem [Federer 2.6.2] transforms the first and the last integral
    into ∫_J ϱ(s) Σ_s(Dg) dL^1 s and ∫_J ϱ(s) τ_s(g) dL^1 s."

    The theorem is applied to the function on U × J mapping (x, s) onto
    χ(x, s) F(x) ϱ(s), where χ is the characteristic function of
    {(x, s) : |x| < s}, F is the integrand of Σ_s(Dg) or τ_s(g), and
    (L^n ⌞ U) × (L^1 ⌞ J) is the product measure of Federer 2.6.1,
    p. 114. The set {(x, s) : |x| < s} is the union over rational q of
    the rectangles {x : |x| < q} × {s : q < s}, hence measurable
    (Federer 2.6.2(2), p. 115); the function is dominated by
    |F(x) ϱ(s)|, which is summable by Federer 2.6.4, p. 118
    ([separated_product_summable]). Its sections are
    [x ↦ χ(x, s) F(x) ϱ(s)], with integral ϱ(s) ∫_{U(0,s)} F dL^n, and
    [s ↦ χ(x, s) F(x) ϱ(s)], with integral F(x) ω(|x|).

    The file also proves the comparison of integrals over U(0, s) and
    U(0, 1) used for the boundedness of [t ↦ Σ_t(Dg) - τ_t(g)]
    (Federer 2.4.4(5), p. 82). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology normedtype ring.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP HilbertFormCompactness InnerMetric
  EuclideanLebesgueDimensions LebesgueScalarMeasure EuclideanLebesgueBoxes
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialFunctionPreimages PartialExtendedOrderLoci PartialAbsolutePartsGraph
  MeasureUP MeasureBasic
  MeasureSplit MeasureFiniteClosure MeasureCountableClosure MeasureAlmostUP
  MeasureAlmostBasic MeasureRestriction RestrictedAlmostEverywhere
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  MeasureAbsoluteSummability MeasureSubsetIntegral RealSubsetIntegralGraph
  RestrictedIntegralIdentity SummableRealFunctionUP SummableRealArithmetic
  SummableRealNormed ScalarCountableEmbedding TotalScalarLpUP
  TotalScalarArithmetic TopologicalBorel BorelRegularMeasureUP
  ProductMeasure ProductRectangleMeasurability ProductFunctionMeasurability
  SeparatedProductIntegral ProductSummableFubini PartialProductSections
  ParameterizedIntegral ParameterizedIntegralUP EllipticGradientTestBound.
From Kolasinski2026 Require Import HsysWeakSolution HsysPushSetting
  HsysSphereTestStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SphereFubini.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation RN := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation J := (@hsys_interval_J R).
Local Notation U := (hsys_ball 0 1 : set T).
Local Notation alpha := (measure_restrict Leb U).
Local Notation beta := (measure_restrict L1 J).

Let hLeb : is_measure Leb := euclidean_lebesgue_is_measure R n.
Let hL1 : is_measure L1 := lebesgue_scalar_is_measure R.
Let ha : is_measure alpha := measure_restrict_is_measure hLeb U.
Let hb : is_measure beta := measure_restrict_is_measure hL1 J.
Local Notation P := (product_measure ha hb).
Let hP : is_measure P := product_measure_is_measure ha hb.

(** Source for [hsys_sphere_ball_measurable]: Federer 2.2.1, p. 59, and
    2.2.3, p. 61: the open ball U(0, s) is a Borel set, and L^n is Borel
    regular ([euclidean_lebesgue_borel_regular]); hence U(0, s) is L^n
    measurable. *)
Lemma hsys_sphere_ball_measurable (s : R) :
  measure_measurable Leb (hsys_ball 0 s : set T).
Proof.
exact: (borel_regular_borel_measurable hLeb
  (euclidean_lebesgue_borel_regular R n) (hsys_ball_borel n s)).
Qed.

(** Source for [hsys_sphere_J_measurable]: Federer 2.2.1, p. 59, and
    2.2.3, p. 61: J is open, hence L^1 measurable. *)
Lemma hsys_sphere_J_measurable : measure_measurable L1 J.
Proof.
apply: lebesgue_scalar_borel_measurable; apply: open_borel_set.
have -> : J = [set s : R | 0 < s] `&` [set s : R | s < 1].
  apply/seteqP; split => s; rewrite /hsys_interval_J /=.
    by move=> /andP[].
  by move=> [-> ->].
by apply: openI; [exact: open_gt | exact: open_lt].
Qed.

(** Source for [hsys_ball_total_integral]: Federer 2.4.10, p. 85:
    the integral of G over U(0, s) is the integral of the function equal
    to G on U(0, s) and to 0 elsewhere. *)
Lemma hsys_ball_total_integral (s : R) (G : X -> R) (c : \bar R) :
  is_measure_integral (measure_restrict Leb (hsys_ball 0 s : set T))
    (real_total_integrand G) c <->
  is_measure_integral Leb
    (real_total_integrand (fun x => if NX x < s then G x else 0)) c.
Proof.
have hon x : (hsys_ball 0 s : set T) x ->
    (if NX x < s then G x else 0) = G x.
  by rewrite /hsys_ball /= subr0 => ->.
have hoff x : ~ (hsys_ball 0 s : set T) x ->
    (if NX x < s then G x else 0) = 0.
  by rewrite /hsys_ball /= subr0 => /negP/negbTE ->.
rewrite (@restricted_integral_zero_extension_iff R T Leb hLeb _ _ _
  (hsys_sphere_ball_measurable s)).
exact: real_subset_integral_total hon hoff.
Qed.

(** Source for [hsys_subball_integral]: Federer 2.4.10, p. 85: for
    0 < s < 1, the L^n ⌞ U(0, s) integral of G is the L^n ⌞ U integral of
    the function equal to G on U(0, s) and to 0 elsewhere. *)
Lemma hsys_subball_integral (s : R) (G : X -> R) (c : \bar R) :
  s < 1 ->
  is_measure_integral (measure_restrict Leb (hsys_ball 0 s : set T))
    (real_total_integrand G) c ->
  is_measure_integral alpha
    (real_total_integrand (fun x => if NX x < s then G x else 0)) c.
Proof.
move=> hs1 /hsys_ball_total_integral hG.
have hon x : U x -> (if NX x < s then G x else 0) =
    (if NX x < s then G x else 0) by [].
have hoff x : ~ U x -> (if NX x < s then G x else 0) = 0.
  rewrite /hsys_ball /= subr0 => hx; case: ifP => // hxs.
  by exfalso; apply: hx; exact: lt_trans hxs hs1.
apply/(@restricted_integral_zero_extension_iff R T Leb hLeb _ _ _
  (hsys_sphere_ball_measurable 1)).
by apply/(real_subset_integral_total _ _ hon hoff).
Qed.

(** Source for [hsys_subball_le]: Federer 2.4.4(5), p. 82: if
    0 <= φ <= ψ, 0 < s <= 1, ∫_{U(0,s)} φ dL^n = a and
    ∫_{U(0,1)} ψ dL^n = c, then a <= c. *)
Lemma hsys_subball_le (s : R) (phi psi : X -> R) (a c : R) :
  s <= 1 -> (forall x, 0 <= phi x <= psi x) ->
  is_measure_integral (measure_restrict Leb (hsys_ball 0 s : set T))
    (real_total_integrand phi) a%:E ->
  is_measure_integral alpha (real_total_integrand psi) c%:E -> a <= c.
Proof.
move=> hs1 hle /hsys_ball_total_integral h1 /hsys_ball_total_integral h2.
apply: (elliptic_total_integral_le hLeb h1 h2) => x.
have /andP[h0 h01] := hle x.
case: ifP => hxs; first by rewrite (lt_le_trans hxs hs1).
by case: ifP => // _; exact: le_trans h01.
Qed.

(** Source for [hsys_cone_measurable]: Federer 2.6.2(2), p. 115: the set
    {(x, s) : |x| < s} is the union of the rectangles
    {x : |x| < q} × {s : q < s} over the rational numbers q, each of
    which is (L^n ⌞ U) × (L^1 ⌞ J) measurable. *)
Lemma hsys_cone_measurable : measure_measurable P [set p | NX p.1 < p.2].
Proof.
have -> : [set p | NX p.1 < p.2] = \bigcup_(q in [set: rat])
    ([set x : T | NX x < ratr q] `*` [set s : R | ratr q < s]).
  apply/seteqP; split => [[x s] /= hxs | [x s] [q _ [/= h1 h2]]].
    have [q] := rat_in_itvoo hxs; rewrite in_itv /= => /andP[h1 h2].
    by exists q.
  exact: lt_trans h1 h2.
apply: (measure_measurable_countable_union hP (countableP _)) => q _.
apply: product_measure_rectangle_measurable.
  apply: measure_restrict_measurable.
  have -> : [set x : T | NX x < ratr q] = hsys_ball 0 (ratr q).
    by apply/seteqP; split => x; rewrite /hsys_ball /= subr0.
  exact: hsys_sphere_ball_measurable.
apply: measure_restrict_measurable; apply: lebesgue_scalar_borel_measurable.
apply: open_borel_set; exact: open_gt.
Qed.

(** Source for [hsys_cone_indicator]: the characteristic function χ of
    {(x, s) : |x| < s}. *)
Definition hsys_cone_indicator (p : X * R) : R :=
  if NX p.1 < p.2 then 1 else 0.

(** Source for [hsys_cone_indicator_measurable]: Federer 2.3.2, p. 73:
    the characteristic function χ of the measurable set
    S = {(x, s) : |x| < s} is measurable, since the preimage of each set
    under χ is one of ∅, S, (X × R) ∖ S and X × R. *)
Lemma hsys_cone_indicator_measurable :
  is_measure_measurable_function P
    (partial_function_total (hsys_cone_indicator : T * R -> RN)).
Proof.
have hS := hsys_cone_measurable.
have hc (c : RN) (W : set RN) : measure_measurable P [set _ : T * R | W c].
  case: (pselect (W c)) => hw.
    have -> : [set _ : T * R | W c] = setT by apply/seteqP; split.
    exact: measure_measurable_whole.
  have -> : [set _ : T * R | W c] = set0 by apply/seteqP; split.
  exact: measure_measurable_empty.
constructor.
  rewrite partial_function_total_domain.
  exact: measure_almost_everywhere_true.
move=> W _; rewrite partial_function_total_preimage.
have -> : (hsys_cone_indicator : T * R -> RN) @^-1` W =
    ([set p : T * R | NX p.1 < p.2] `&` [set _ | W 1]) `|`
    (~` [set p : T * R | NX p.1 < p.2] `&` [set _ | W 0]).
  apply/seteqP; split => p; rewrite /hsys_cone_indicator /=.
    by case: ifP => hp hw; [left | right; split => // /negbT; rewrite hp].
  case=> [[-> //]|[/negP/negbTE -> //]].
apply: measure_measurable_union => //.
  exact: measure_measurable_intersection.
apply: measure_measurable_intersection => //.
exact: measure_measurable_complement.
Qed.

Variables (rho omega : R -> R).
Hypothesis hrhoS : summable_real_functions beta rho.
Hypothesis homega : forall x : X, NX x < 1 ->
  is_measure_integral beta
    (real_total_integrand (fun s => if NX x < s then rho s else 0))
    (omega (NX x))%:E.
Variables (F : X -> R) (Phi : R -> R).
Hypothesis hF : summable_real_functions alpha F.
Hypothesis hPhi : forall s, J s ->
  is_measure_integral (measure_restrict Leb (hsys_ball 0 s : set T))
    (real_total_integrand F) (Phi s)%:E.

Local Notation f :=
  (fun p : X * R => hsys_cone_indicator p * (F p.1 * rho p.2)).

(** Source for [hsys_cone_product_summable]: Federer 2.6.2, p. 115, and
    2.4.4(5): [(x, s) ↦ χ(x, s) F(x) ϱ(s)] is (L^n ⌞ U) × (L^1 ⌞ J)
    measurable and dominated by |F(x) ϱ(s)|, which is summable by
    Federer 2.6.4, p. 118 ([separated_product_summable]). *)
Lemma hsys_cone_product_summable :
  is_measure_summable P (real_total_integrand f).
Proof.
have hFm := (summable_real_function_in_normed_collection ha hF).1.
have hrm := (summable_real_function_in_normed_collection hb hrhoS).1.
have hFr := product_measurable_scalar_function ha hb hFm hrm.
have hm := measurable_total_scalar_product hP hsys_cone_indicator_measurable
  hFr.
have hmeas := scalar_real_integrand_measurable hP hm.
have hsum := summable_real_absolute hP (separated_product_summable ha hb hF
  hrhoS).
have hdom : measure_almost_everywhere P (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand f))
    (real_total_integrand (fun p : X * R => `|F p.1 * rho p.2|))).
  apply: (measure_almost_everywhere_mono hP _
    (measure_almost_everywhere_true hP)) => p _.
  exists (`|f p|)%:E, (`|F p.1 * rho p.2|)%:E; split.
    exists (f p)%:E.
    by split; first exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin /hsys_cone_indicator; case: ifP => _.
    by rewrite mul1r.
  by rewrite mul0r normr0.
by have [hs _] := measure_dominated_summable hP hmeas hsum hdom.
Qed.

(** Source for [hsys_sphere_fubini]: Kolasiński (2026), proof of 3.6,
    last sentence before "This proves (1)": by Fubini's theorem, Federer
    2.6.2(4), p. 115 ([product_summable_fubini]), applied to
    χ(x, s) F(x) ϱ(s),
      ∫_J ϱ(s) Φ(s) dL^1 s = ∫_U ω(|x|) F(x) dL^n x,
    where Φ(s) = ∫_{U(0,s)} F dL^n and
    ω(|x|) = ∫_{J ∩ {s : s > |x|}} ϱ dL^1. *)
Theorem hsys_sphere_fubini : exists I : R,
  is_measure_integral beta (real_total_integrand (fun s => rho s * Phi s))
    I%:E /\
  is_measure_integral alpha (real_total_integrand (fun x => omega (NX x) * F x))
    I%:E.
Proof.
have [I hI] := hsys_cone_product_summable.
have [hv hh] := product_summable_fubini hI.
exists I; split.
  apply: (measure_integral_almost_equal hb hh).
  apply/(restricted_almost_everywhere_iff L1 J).
  apply: (measure_almost_everywhere_mono hL1 _
    (measure_almost_everywhere_true hL1)) => s _ hs.
  exists (rho s * Phi s)%:E; split; last exact/real_total_integrand_graph.
  apply/(parameterized_integral_specification alpha _ s _).
  have h := real_total_integral_scale ha (rho s)
    (hsys_subball_integral (andP hs).2 (hPhi hs)).
  have e : (fun x => rho s * (if NX x < s then F x else 0)) =
      (fun x => f (x, s)).
    apply: funext => x; rewrite /hsys_cone_indicator /=.
    by case: ifP => _; rewrite ?mul1r ?mul0r ?mulr0 // mulrC.
  rewrite e in h; apply: (measure_integral_graph_equivalent _ h) => x z.
  by [].
apply: (measure_integral_almost_equal ha hv).
apply/(restricted_almost_everywhere_iff Leb U).
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_true hLeb)) => x _ hx.
exists (omega (NX x) * F x)%:E; split; last exact/real_total_integrand_graph.
apply/(parameterized_integral_specification beta _ x _).
have hx1 : NX x < 1 by move: hx; rewrite /hsys_ball /= subr0.
have h := real_total_integral_scale hb (F x) (homega hx1).
have e : (fun s => F x * (if NX x < s then rho s else 0)) =
    (fun s => f (x, s)).
  apply: funext => s; rewrite /hsys_cone_indicator /=.
  by case: ifP => _; rewrite ?mul1r ?mul0r ?mulr0.
rewrite e mulrC in h; apply: (measure_integral_graph_equivalent _ h) => s z.
by [].
Qed.

End SphereFubini.

Section OmegaSection.
Variable R : realType.
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation J := (@hsys_interval_J R).
Local Notation beta := (measure_restrict L1 J).
Let hL1 : is_measure L1 := lebesgue_scalar_is_measure R.
Let hb : is_measure beta := measure_restrict_is_measure hL1 J.

Variables (rho omega : R -> R) (b : R).
Hypothesis hb1 : b < 1.
Hypothesis hrho0 : forall s, s <= 0 \/ b <= s -> rho s = 0.
Hypothesis homega : forall t, t <= 1 -> is_measure_subset_integral L1
  `[Num.max t 0, 1] (real_total_integrand rho) (omega t)%:E.

(** Source for [hsys_omega_section]: Kolasiński (2026), proof of 3.6:
    ω(t) = ∫_{J ∩ {s : s > t}} ϱ dL^1 for 0 <= t < 1. The functions
    equal to ϱ on {s : t <= s <= 1} and on J ∩ {s : t < s}, and to 0
    elsewhere, agree except at t, since ϱ(1) = 0 and ϱ(0) = 0; the set
    {t} is L^1 null (Federer 2.4.10, p. 85, and 2.5.17, p. 111). *)
Lemma hsys_omega_section (t : R) : 0 <= t < 1 ->
  is_measure_integral beta
    (real_total_integrand (fun s => if t < s then rho s else 0))
    (omega t)%:E.
Proof.
move=> /andP[ht0 ht1].
have h0 := homega (ltW ht1).
have em : Num.max t 0 = t by apply/max_idPl.
rewrite em in h0.
pose g1 s := if s \in `[t, 1] then rho s else 0.
have hon1 s : `[t, 1] s -> g1 s = rho s.
  by move=> hs; rewrite /g1 ifT //; exact: mem_set.
have hoff1 s : ~ `[t, 1] s -> g1 s = 0.
  by move=> hs; rewrite /g1 ifF //; apply/negP => /set_mem.
have h1 := (real_subset_integral_total L1 _ hon1 hoff1).1 h0.
pose g2 s := if 0 < s < 1 then (if t < s then rho s else 0) else 0.
have heq s : s != t -> g1 s = g2 s.
  have hmem : (s \in `[t, 1]) = (t <= s <= 1).
    apply/idP/idP => [/set_mem|h]; first by rewrite /= in_itv.
    by apply: mem_set; rewrite /= in_itv.
  move=> hst; rewrite /g1 /g2 hmem.
  have [hts|hts] := ltP t s; last first.
    have hst' : s < t by rewrite lt_neqAle hst hts.
    by rewrite leNgt hst' /=; case: ifP.
  have hs0 : 0 < s := le_lt_trans ht0 hts.
  rewrite (ltW hts) hs0 /=.
  have [hs1|hs1] := ltP s 1; first by rewrite (ltW hs1).
  case: ifP => // hs1'.
  have es : s = 1 by apply/eqP; rewrite eq_le hs1' hs1.
  by apply: hrho0; right; rewrite es; exact: ltW.
have hae : measure_almost_equal L1 (real_total_integrand g1)
    (real_total_integrand g2).
  have hsub : ~` partial_function_agreement (real_total_integrand g1)
      (real_total_integrand g2) `<=` `[t, t].
    move=> s hs; rewrite /= in_itv /=.
    have [est|nst] := eqVneq s t; first by rewrite est lexx.
    exfalso; apply: hs; exists (g1 s)%:E.
    split; first exact/real_total_integrand_graph.
    by apply/real_total_integrand_graph; rewrite heq.
  have := measure_mono hL1 hsub; rewrite lebesgue_scalar_segment // subrr.
  move=> hle; apply/eqP; rewrite eq_le hle.
  exact: measure_nonnegative.
have h2 := measure_integral_almost_equal hL1 h1 hae.
have hon2 s : J s -> g2 s = (if t < s then rho s else 0).
  by rewrite /g2 /hsys_interval_J /= => ->.
have hoff2 s : ~ J s -> g2 s = 0.
  by rewrite /g2 /hsys_interval_J /= => /negP/negbTE ->.
apply/(@restricted_integral_zero_extension_iff R R L1 hL1 _ _ _
  (@hsys_sphere_J_measurable R)).
by apply/(real_subset_integral_total L1 _ hon2 hoff2).
Qed.

(** Source for [hsys_rho_summable_J]: ϱ is L^1 ⌞ J summable, with
    integral ω(0) (Federer 2.4.10, p. 85). *)
Lemma hsys_rho_summable_J : summable_real_functions beta rho.
Proof.
have h := hsys_omega_section (t := 0) (andb_true_intro (conj (lexx 0) ltr01)).
exists (omega 0); apply: (measure_integral_almost_equal hb h).
apply/(restricted_almost_everywhere_iff L1 J).
apply: (measure_almost_everywhere_mono hL1 _
  (measure_almost_everywhere_true hL1)) => s _ hs.
exists (rho s)%:E; split; last exact/real_total_integrand_graph.
apply/real_total_integrand_graph.
by move: hs; rewrite /hsys_interval_J /= => /andP[-> _].
Qed.

End OmegaSection.
