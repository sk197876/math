(** Allard (1972), 2.8(5), printed p. 428; blueprint al:2.8(5) and
    rem:2.8(5), with U = R^n. Let mu be a Radon measure over R^n such that,
    for mu almost all x, 0 < Θ^{*k}(mu, x) < ∞ and Tan^k(mu, x) ⊆ im T for
    some T ∈ G(n, k). Then:
    - every compact subset of {x : a < Θ^{*k}(mu, x) < b} is (H^k, k)
      rectifiable whenever 0 < a < b < ∞ ([allard_2_8_5_a]);
    - {x : 0 < Θ^{*k}(mu, x) < ∞} is countably (H^k, k) rectifiable
      ([allard_2_8_5_b]);
    - mu = H^k ⌞ Θ^k(mu, ·) ([allard_2_8_5_c]).
    Tan^k(mu, x) is Federer's approximate tangent cone of 3.2.16, p. 252,
    which coincides with Allard's by [allard_rem_2_8_3_tangent]. The first
    assertion is the corrected statement of rem:2.8(5).

    For each natural number j let Y_j be the Borel set of points x with
    |x| ≤ j and (j + 1)^{-1} < Θ^{*k}(mu, x) < j + 1. The cones about the
    orthogonal complement of im T have zero density by Federer 3.2.16, and
    Federer 3.3.17, p. 300, applied to mu ⌞ Y_j shows that Y_j is (H^k, k)
    rectifiable. The pieces D_j = Y_j ~ (Y_0 ∪ ... ∪ Y_{j-1}) are disjoint.
    The Radon–Nikodym density of mu ⌞ D_j with respect to H^k ⌞ D_j
    (Federer 2.9.7, p. 156) equals Θ^k(mu, ·) almost everywhere, by 2.8(4)(a),
    Federer 2.9.8, p. 156, and 2.10.19(4), p. 181. The measures mu and
    H^k ⌞ Θ^k(mu, ·) agree on each piece and vanish outside their union. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions cardinality reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations GrassmannSubspaces
  ModuleQuotient Hom EuclideanInnerProduct InnerNorm InnerMetric InnerProductUP
  InnerNormInequalities Bilinear HilbertFormCompactness InnerNormalization
  RealNormUP NormMetric MetricSetDistanceSealed MetricSetDistanceUP
  MetricSetDistanceBasic SubspaceDistanceSeminorm ConeAngleUnitNormalization
  StructureCone StructureConeBasic StructureConeUP StructureSmallConeCriterionUP
  StructureSmallConeRectifiability StructureRectifiableDensityStrata
  ApproximateNormalUnitDirections CompactNontangentDirections
  MeasureApproximateTangentUP PartialFunctionUP PartialFunctionBasic
  PartialFunctionExtensionality PartialZeroExtension PartialZeroExtensionLaws
  PartialExtendedOrderLoci MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureRestriction MeasureSplit MeasureFiniteClosure
  MeasureCountableClosure BorelRegularMeasureUP BorelRegularRestriction
  BorelRegularFiniteRestriction TopologicalBorel CompactFiniteCover
  MetricClosedBalls EuclideanClosedBallCompact EuclideanBallVolume
  MetricDensities MetricDensityZero MetricDensityMonotonicity
  MetricDensityNumericalBounds MetricDensityZeroUnions PositiveRadiusLimits
  PositiveRadiusEventualCongruence HausdorffMeasure HausdorffSphericalComparison
  SphericalMetricDensityTheorems FiniteUpperDensityHausdorffBound
  EuclideanFiniteMeasureDensityOne MeasureDerivationContext
  MeasureAbsoluteContinuity MeasureDensityUP MeasureDensity
  MeasureDensityTransfer MeasureDensityNullSets MeasureSubsetIntegral
  MeasureDisjointLocalAgreement RectifiableSetUP
  CountablyMeasureRectifiableOperations HausdorffClosedCoverAgreement
  MeasureUpperAlmostEquality ExtendedRealOrderTopology MeasureIntegralBounds.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces
  AllardOrthogonalComplement AllardMeasures AllardRadonMeasures
  AllardRectifiableDensity AllardRectifiabilityEquivalence
  AllardDensityIdentification.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Preliminaries.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation RnM := (inner_metric_space hBn).
Local Notation N := (inner_norm hBn).
Local Notation NX := (inner_norm_real_norm hBn).
Local Notation GA := (projection_grassmann R n k).
Local Notation im T := [set v : Rn | exists w, (set_val T : Hom Rn Rn) w = v].
Local Notation cball j := (metric_closed_ball (0 : RnM) j%:R).

(** Source for [allard_compact_origin_ball]: a compact subset of R^n lies
    in the closed ball B(0, j) for some natural number j, because the open
    balls U(0, j) cover it. Supporting lemma. *)
Lemma allard_compact_origin_ball (K : set RnM) :
  compact K -> exists j : nat, K `<=` cball j.
Proof.
move=> hK.
pose f (j : nat) : set RnM := [set x | mdist (0 : RnM) x < j%:R].
have hcov : K `<=` cover [set: nat] f.
  move=> x _; exists (Num.bound (mdist (0 : RnM) x))=> //.
  exact: archi_boundP (mdist_ge0 _ _).
have [D _ hD] := compact_open_finite_cover hK
  (fun j _ => metric_open_ball_open (0 : RnM) j%:R) hcov.
exists (\max_(j <- enum_fset D) j)=> x /hD [j hj hx].
apply: ltW; apply: lt_le_trans hx _; rewrite ler_nat.
exact: (@leq_bigmax_seq _ _ xpredT id j hj).
Qed.

(** Source for [allard_closed_ball_inside]: by the triangle inequality, if
    |a| ≤ j and r ≤ 1, then B(a, r) ⊆ B(0, j + 1). Supporting lemma. *)
Lemma allard_closed_ball_inside (a : RnM) (j : nat) (r : R) :
  cball j a -> r <= 1 -> metric_closed_ball a r `<=` cball j.+1.
Proof.
move=> ha hr z hz.
have ht := metric_triangle (0 : RnM) a z.
move: ha hz; rewrite /metric_closed_ball /= -natr1 => ha hz; lra.
Qed.

(** Source for [allard_closed_ball_mono]: B(0, j) ⊆ B(0, j + 1). Supporting
    lemma. *)
Lemma allard_closed_ball_mono (j : nat) : cball j `<=` cball j.+1.
Proof.
rewrite /metric_closed_ball /= => z hz.
by apply: le_trans hz _; rewrite ler_nat.
Qed.

(** Source for [allard_density_local]: Federer 2.10.19, p. 181: the upper
    and lower densities of mu and nu at a agree if mu(B(a, r)) = nu(B(a, r))
    for 0 < r < d. Supporting lemma. *)
Lemma allard_density_local (mu nu : set RnM -> \bar R) (a : RnM) (d : R) :
  0 < d -> (forall r, 0 < r -> r < d ->
    mu (metric_closed_ball a r) = nu (metric_closed_ball a r)) ->
  upper_metric_density k mu a = upper_metric_density k nu a /\
  lower_metric_density k mu a = lower_metric_density k nu a.
Proof.
move=> hd heq; rewrite /upper_metric_density /lower_metric_density.
apply: (positive_radius_limits_eventual_congr hd)=> r /andP [hr hrd].
by rewrite /metric_ball_density heq.
Qed.

(** Source for [allard_density_split]: Federer 2.10.19, p. 181: if
    B(x, d) ⊆ W, Θ^k(mu ⌞ A, x) = y and Θ^k(mu ⌞ (W ~ A), x) = 0, then
    Θ^k(mu, x) = y, since mu(B(x, r)) ≤ mu(A ∩ B(x, r)) + mu((W ~ A) ∩
    B(x, r)) for 0 < r < d. Supporting lemma. *)
Lemma allard_density_split (mu : set RnM -> \bar R) (A W : set RnM) (x : RnM)
    (d y : R) :
  is_measure mu -> 0 < d -> metric_closed_ball x d `<=` W ->
  partial_function_graph (metric_density k (measure_restrict mu A)) x y%:E ->
  partial_function_graph
    (metric_density k (measure_restrict mu (W `\` A))) x 0%E ->
  partial_function_graph (metric_density k mu) x y%:E.
Proof.
move=> hm hd hW hA h0.
have [hAu hAl] := (metric_density_graph _ _ _ _).1 hA.
have [h0u _] := (metric_density_graph _ _ _ _).1 h0.
pose h (b : bool) := metric_ball_density k
  (measure_restrict mu (if b then A else W `\` A)) x.
have hle (r : R) : 0 < r < d ->
    (metric_ball_density k mu x r <= h true r + h false r)%E.
  move=> /andP [hr hrd].
  rewrite /h /metric_ball_density /measure_restrict -ge0_muleDl;
    [|exact: measure_nonnegative hm _|exact: measure_nonnegative hm _].
  apply: lee_wpmul2r.
    rewrite inve_ge0 lee_fin; apply: mulr_ge0.
      exact: ltW (euclidean_unit_ball_volumeE R k).2.
    by apply: exprn_ge0; exact: ltW.
  apply: measure_binary_cover hm _ _ _ _ => z hz.
  case: (pselect (A z))=> hAz; [left | right]; split=> //.
  split=> //; apply: hW; move: hz; rewrite /metric_closed_ball /= => hz; lra.
have [_ hup] := positive_radius_limits_eventual_comparison hd hle.
have hsum : (positive_radius_upper_limit (fun r => h true r + h false r)
    <= (\sum_(b : bool) (if b then y else 0))%:E)%E.
  apply: (@finite_radius_upper_sum_comparison R bool _ h)=> [[]|r hr].
  - by move: hAu; rewrite /upper_metric_density /h /= => ->.
  - by move: h0u; rewrite /upper_metric_density /h /= => ->.
  - by rewrite big_bool.
rewrite big_bool /= addr0 in hsum.
have hlow : (y%:E <= lower_metric_density k mu x)%E.
  have [hl _] := @metric_densities_monotone R RnM k (measure_restrict mu A) mu x
    (fun B => measure_mono hm (@subIsetr _ A B)).
  by rewrite -hAl.
have hord := metric_densities_ordered k mu x.
apply/metric_density_graph; split; apply/le_anti/andP; split.
- exact: le_trans hup hsum.
- exact: le_trans hlow hord.
- exact: le_trans hord (le_trans hup hsum).
- exact: hlow.
Qed.

(** Source for [allard_cone_zero_density]: Allard 2.8(5), p. 428, and
    Federer 3.2.16, p. 252: if Tan^k(mu, a) ⊆ im T, V is a subspace
    orthogonal to im T and 0 < s < 1, then the cone
    X(a, ∞, V, s) of Federer 3.3.1, p. 293, has zero density at a. The unit
    vectors v with dist(v, V) ≤ s form a compact set disjoint from im T,
    since dist(v, V) ≥ |v| for v ∈ im T. The proof follows Federer's
    [approximate_normal_cone_zero_density]. Supporting lemma. *)
Lemma allard_cone_zero_density (mu : set RnM -> \bar R) (a : RnM) (T : GA) l
    (V : G Rn l) (s : R) :
  is_measure mu ->
  measure_approximate_tangent_cone NX mu k a `<=` im T ->
  (forall v z : Rn, im T v -> grassmann_val V z ->
    euclidean_inner_product v z = 0) ->
  0 < s < 1 ->
  partial_function_graph (@metric_density R RnM k
    (measure_restrict mu (structure_cone V a +oo s))) a 0%E.
Proof.
move=> hMu hTan hOrth /andP[hs hs1].
pose A : set RnM := [set u | grassmann_val V u].
have hA : A !=set0 := structure_plane_nonempty V.
pose d := @MetricSetDistance.value R RnM A hA.
have hd : is_metric_set_distance A d :=
  @MetricSetDistance.laws R RnM A hA.
pose C : set RnM := [set v | N v = 1 /\ d v <= s].
have hCompact : compact C :=
  @approximate_normal_unit_directions_compact R n l V d s hd.
have hOutside v : C v -> ~ measure_approximate_tangent_cone NX mu k a v.
  move=> [hv hdv] /hTan hvT.
  have h1 : 1 <= d v.
    apply: (metric_set_distance_greatest hd)=> z hz.
    rewrite inner_metric_distanceE.
    have hvz : euclidean_inner_product v (v - z) = 1.
      rewrite (bilBr (inner_bilinear hBn)) (hOrth v z hvT hz) subr0.
      by rewrite -(inner_norm_sqr hBn) hv expr1n.
    have := inner_cauchy_upper hBn v (v - z).
    by rewrite hvz hv mul1r.
  by move: (le_trans h1 hdv); rewrite leNgt hs1.
have hHull := @compact_nontangent_direction_hull_zero_density R Rn N NX mu k a C
  hMu hCompact hOutside.
apply: (@metric_restricted_density_zero_subset R RnM k mu
  (structure_cone V a +oo s) (positive_directional_hull a C) a hMu _ hHull).
move=> x hx.
have [hAngle _] := ((@structure_cone_specification R n l V a +oo s)
  d hd x).1 hx.
pose v := (x - a)%R.
have hInvS : (0 <= s^-1)%R by rewrite invr_ge0; exact: ltW hs.
have hVPositive : (0 < N v)%R.
  exact: le_lt_trans (mulr_ge0 hInvS
    (metric_set_distance_nonnegative hd v)) hAngle.
have hV : v != 0 by rewrite -(inner_norm_gt0 hBn).
pose w := inner_normalize hBn v.
have hUnit : N w = 1 := inner_normalize_norm _ hV.
have hdNorm : @is_metric_set_distance R (real_norm_metric_space NX)
    [set u | grassmann_val V u] d.
  constructor.
  - move=> y z hz; exact: (metric_set_distance_lower hd y hz).
  - move=> y t hLower; apply: (metric_set_distance_greatest hd)=> z hz.
    exact: hLower z hz.
have hSeminorm := @subspace_distance_is_seminorm R Rn N NX
  (grassmann_val V) d hdNorm.
have hDistance : d w <= s.
  rewrite /w /inner_normalize (real_seminorm_scale hSeminorm) normrV;
    last by rewrite unitfE inner_norm_eq0.
  change (is_true (`|N v|^-1 * d v <= s)%R).
  rewrite (ger0_norm (ltW hVPositive)).
  exact: ltW (@cone_angle_unit_normalization R s (N v) (d v) hs
    hVPositive hAngle).
change (exists (t : R) (y : Rn), 0 < t /\ C y /\ x = a + t *: y).
exists (N v); exists w; split; first exact: hVPositive.
split; first by split.
by rewrite /w (inner_normalizeK _ hV) /v addrC subrK.
Qed.

(** Source for [allard_natural_bound]: by the Archimedean property of R,
    given r ≥ 0, a > 0 and b ≥ 0 there is a natural number j with r ≤ j,
    (j + 1)^{-1} < a and b ≤ j + 1. Supporting lemma. *)
Lemma allard_natural_bound (r a b : R) : 0 <= r -> 0 < a -> 0 <= b ->
  exists j : nat, [/\ r <= j%:R, j.+1%:R^-1 < a & b <= j.+1%:R].
Proof.
move=> hr ha hb.
have hai : 0 <= a^-1 by rewrite invr_ge0 ltW.
pose j := maxn (Num.bound r) (maxn (Num.bound a^-1) (Num.bound b)).
have hr' := archi_boundP hr; have ha' := archi_boundP hai.
have hb' := archi_boundP hb.
have h1 : (Num.bound r)%:R <= j%:R :> R by rewrite ler_nat leq_maxl.
have h2 : (Num.bound a^-1)%:R <= j%:R :> R.
  by rewrite ler_nat (leq_trans _ (leq_maxr _ _)) // leq_maxl.
have h3 : (Num.bound b)%:R <= j%:R :> R.
  by rewrite ler_nat (leq_trans _ (leq_maxr _ _)) // leq_maxr.
have hj : j%:R <= j.+1%:R :> R by rewrite ler_nat.
exists j; split; first lra.
- rewrite invf_plt ?posrE ?ltr0Sn //; lra.
- lra.
Qed.

End Preliminaries.

Section Criterion.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation RnM := (inner_metric_space hBn).
Local Notation N := (inner_norm hBn).
Local Notation NX := (inner_norm_real_norm hBn).
Local Notation GA := (projection_grassmann R n k).
Local Notation im T := [set v : Rn | exists w, (set_val T : Hom Rn Rn) w = v].
Local Notation cball j := (metric_closed_ball (0 : RnM) j%:R).
Local Notation HK := (@hausdorff_measure R RnM k).
Local Notation zero := (0 : extended_real_line R).

Variable mu : set RnM -> \bar R.
Local Notation psi j := (measure_restrict mu (cball j.+1)).
Local Notation Y j :=
  (structure_rectifiable_density_stratum k mu (cball j) j.+1%:R).
Local Notation piece j :=
  (Y j `\` \bigcup_(i in [set i : nat | (i < j)%N]) Y i).
Hypothesis hmu : is_allard_radon_measure mu.
Hypothesis hkn : (k <= n)%N.
Hypothesis hae : measure_almost_everywhere mu [set x |
  (0 < upper_metric_density k mu x < +oo)%E /\
  exists T : GA, measure_approximate_tangent_cone NX mu k x `<=` im T].

Let hm : is_measure mu :=
  ((allard_2_6_1 mu).1 (allard_radon_borel_regular hmu)).1.
Let hb : is_borel_regular_measure mu :=
  ((allard_2_6_1 mu).1 (allard_radon_borel_regular hmu)).2.
Let hfin : forall K : set RnM, compact K -> (mu K < +oo)%E :=
  allard_radon_compact_finite hmu.
Let hHm : is_measure HK := @hausdorff_measure_is_measure R RnM k.
Let hHb : is_borel_regular_measure HK :=
  @hausdorff_measure_borel_regular R RnM k.

(** Source for [allard_ball_restriction_facts]: Federer 2.1.2, p. 54, and
    2.2.3, p. 61: mu ⌞ B(0, j + 1) is a finite Borel regular measure.
    Supporting lemma. *)
Lemma allard_ball_restriction_facts (j : nat) :
  [/\ is_measure (psi j), is_borel_regular_measure (psi j)
    & (psi j setT < +oo)%E].
Proof.
split.
- exact: measure_restrict_is_measure hm _.
- apply: (borel_regular_restrict_borel hm hb).
  exact: closed_borel_set (@metric_closed_ball_closed R RnM (0 : RnM) j.+1%:R).
- rewrite /measure_restrict setIT.
  exact: hfin (@euclidean_closed_metric_ball_compact R n 0 _).
Qed.

(** Source for [allard_ball_restriction_derivation]: Federer 2.9.1, p. 152:
    mu ⌞ B(0, j + 1) belongs to the class of measures of the derivation
    theory. Supporting lemma. *)
Lemma allard_ball_restriction_derivation (j : nat) :
  is_derivation_measure (psi j).
Proof.
have [h1 h2 h3] := allard_ball_restriction_facts j.
by split=> // A _; exact: le_lt_trans (measure_mono h1 (@subsetT _ A)) h3.
Qed.

(** Source for [allard_ball_restriction_density]: Federer 2.10.19, p. 181:
    Θ^{*k}(mu ⌞ B(0, j + 1), a) = Θ^{*k}(mu, a) for |a| ≤ j. Supporting
    lemma. *)
Lemma allard_ball_restriction_density (j : nat) (a : RnM) :
  cball j a -> upper_metric_density k (psi j) a = upper_metric_density k mu a.
Proof.
move=> ha; apply: (@allard_density_local R n k (psi j) mu a 1 ltr01 _).1.
move=> r hr hr1; rewrite /measure_restrict setIidr //.
exact: allard_closed_ball_inside ha (ltW hr1).
Qed.

(** Source for [allard_stratum_ball]: Y_j ⊆ B(0, j + 1). Supporting lemma. *)
Lemma allard_stratum_ball (j : nat) : Y j `<=` cball j.+1.
Proof. by move=> x [hx _]; exact: allard_closed_ball_mono hx. Qed.

(** Source for [allard_stratum_measurable]: Y_j is a Borel set
    ([structure_rectifiable_density_stratum_borel], from Federer 3.3.18,
    p. 301), hence measurable for the Borel regular measures mu and H^k
    (Federer 2.2.3, p. 61). Supporting lemma. *)
Lemma allard_stratum_measurable (j : nat) :
  measure_measurable mu (Y j) /\ measure_measurable HK (Y j).
Proof.
have hB := @structure_rectifiable_density_stratum_borel R RnM k mu (cball j)
  j.+1%:R hm (closed_borel_set
    (@metric_closed_ball_closed R RnM (0 : RnM) j%:R)).
by split; [apply: (borel_regular_borel_measurable hm hb) |
  apply: (borel_regular_borel_measurable hHm hHb)].
Qed.

(** Source for [allard_stratum_finite]: mu(Y_j) ≤ mu(B(0, j)) < ∞.
    Supporting lemma. *)
Lemma allard_stratum_finite (j : nat) : (mu (Y j) < +oo)%E.
Proof.
apply: le_lt_trans (measure_mono hm (fun x (hx : Y j x) => hx.1)) _.
exact: hfin (@euclidean_closed_metric_ball_compact R n 0 _).
Qed.

(** Source for [allard_stratum_comparison]: Allard 2.8(5), p. 428, and
    Federer 2.10.19(1)(3), p. 181: for S ⊆ Y_j,
    (j + 1)^{-1} H^k(S) ≤ mu(S) ≤ 2^k (j + 1) H^k(S). The densities of mu
    and mu ⌞ B(0, j + 1) agree on B(0, j). Supporting lemma. *)
Lemma allard_stratum_comparison (j : nat) (S : set RnM) : S `<=` Y j ->
  ((j.+1%:R^-1)%:E * HK S <= mu S /\
    mu S <= (2 ^+ k * j.+1%:R)%:E * HK S)%E.
Proof.
move=> hS.
have [h1 h2 h3] := allard_ball_restriction_facts j.
have hSb : S `<=` cball j.+1 by move=> x /hS /allard_stratum_ball.
have hSY : S `<=` structure_rectifiable_density_stratum k (psi j) (cball j)
    j.+1%:R.
  move=> a /hS [ha hd]; split=> //.
  by rewrite (allard_ball_restriction_density ha).
have -> : mu S = psi j S by rewrite /measure_restrict setIidr.
exact: (@structure_rectifiable_density_stratum_comparisons R RnM k (psi j)
  (cball j) S j.+1%:R h1 h2 h3 (ltr0Sn _ _) hSY).
Qed.

(** Source for [allard_stratum_hausdorff_bound]: H^k(S) ≤ (j + 1) mu(S)
    for S ⊆ Y_j, by [allard_stratum_comparison]. Supporting lemma. *)
Lemma allard_stratum_hausdorff_bound (j : nat) (S : set RnM) : S `<=` Y j ->
  (HK S <= j.+1%:R%:E * mu S)%E.
Proof.
move=> hS; have [h _] := allard_stratum_comparison hS.
have hj : (0 <= j.+1%:R%:E :> \bar R)%E by rewrite lee_fin.
have := lee_wpmul2l hj h.
by rewrite muleA -EFinM mulfV ?pnatr_eq0 // mul1e.
Qed.

(** Source for [allard_stratum_null]: for S ⊆ Y_j, mu(S) = 0 if and only if
    H^k(S) = 0, by [allard_stratum_comparison]. Supporting lemma. *)
Lemma allard_stratum_null (j : nat) (S : set RnM) : S `<=` Y j ->
  mu S = 0%E <-> HK S = 0%E.
Proof.
move=> hS; have [_ h2] := allard_stratum_comparison hS.
split=> h0; apply/le_anti/andP; split.
- by have := allard_stratum_hausdorff_bound hS; rewrite h0 mule0.
- exact: measure_nonnegative hHm _.
- by move: h2; rewrite h0 mule0.
- exact: measure_nonnegative hm _.
Qed.

(** Source for [allard_stratum_rectifiable]: Allard 2.8(5), p. 428: Y_j is
    (H^k, k) rectifiable. For mu almost all a ∈ Y_j, Tan^k(mu, a) ⊆ im T
    for some T ∈ G(n, k) and Θ^{*k}(mu ⌞ Y_j, a) = Θ^{*k}(mu, a) > 0 by
    Federer 2.9.11
    ([euclidean_finite_measure_restriction_upper_density_agreement]);
    the cone about the orthogonal complement of im T with s = 1/2 has zero
    density ([allard_cone_zero_density]). Federer 3.3.17, p. 300, shows
    that Y_j is (mu ⌞ Y_j, k) rectifiable, and [allard_stratum_null]
    transfers the null set to H^k. Supporting lemma. *)
Lemma allard_stratum_rectifiable (j : nat) :
  is_measure_m_rectifiable HK k (Y j).
Proof.
have [hpm hpb hpf] := allard_ball_restriction_facts j.
have hYb := @allard_stratum_ball j.
pose phi := measure_restrict mu (Y j).
have hphi : is_structure_measure phi.
  split; first exact: measure_restrict_is_measure hm _.
  move=> S hS; apply: measure_restrict_measurable.
  exact: (borel_regular_borel_measurable hm hb) (closed_borel_set hS).
have hphiY : (phi (Y j) < +oo)%E.
  by rewrite /phi /measure_restrict setIid; exact: allard_stratum_finite.
have hphiYY : measure_restrict phi (Y j) = measure_restrict (psi j) (Y j).
  apply/funext=> A; rewrite /phi /measure_restrict setIA setIid.
  by rewrite setIA (setIidr hYb).
pose G1 := [set x | (0 < upper_metric_density k mu x < +oo)%E /\
  exists T : GA, measure_approximate_tangent_cone NX mu k x `<=` im T].
pose G2 := [set a | upper_metric_density k (measure_restrict (psi j) (Y j)) a =
  upper_metric_density k (psi j) a].
have hG2 : mu (cball j.+1 `&` (Y j `\` G2)) = 0%E :=
  @euclidean_finite_measure_restriction_upper_density_agreement R n k (psi j)
    (Y j) (allard_ball_restriction_derivation j) hpf.
have hs : 0 < (2^-1 : R) < 1 by apply/andP; split; lra.
have hpoint a : Y j a -> G1 a -> G2 a ->
    structure_small_cone_density_at k phi (Y j) a.
  move=> hYa [_ [T hT]] hG2a.
  have hperp := allard_2_3_perp hkn (projection_grassmannP T).
  pose V := orthogonal_projector_image hperp.
  have hOrth (v z : Rn) : im T v -> grassmann_val V z ->
      euclidean_inner_product v z = 0.
    move=> [w <-] /orthogonal_projector_imageE [x <-].
    exact: orthogonal_projector_perp_orthogonal (projection_grassmannP T) w x.
  have hcone := @allard_cone_zero_density R n k mu a T (n - k) V 2^-1 hm hT
    hOrth hs.
  have [hcone0 _] := (metric_density_graph _ _ _ _).1 hcone.
  exists V, 2^-1; split=> //.
  have hle : (upper_metric_density k (measure_restrict phi
      (Y j `&` structure_cone V a +oo 2^-1)) a <= 0)%E.
    rewrite -hcone0.
    have [_ h] := @metric_densities_monotone R RnM k (measure_restrict phi
      (Y j `&` structure_cone V a +oo 2^-1))
      (measure_restrict mu (structure_cone V a +oo 2^-1)) a
      (fun B => measure_mono hm (fun x (hx : (Y j `&` ((Y j `&`
        structure_cone V a +oo 2^-1) `&` B)) x) => conj hx.2.1.2 hx.2.2)).
    exact: h.
  apply: le_lt_trans hle _.
  have hG2a' : upper_metric_density k (measure_restrict (psi j) (Y j)) a =
    upper_metric_density k (psi j) a := hG2a.
  have [hca hda] := hYa.
  move: hda => /andP [hda _].
  apply: mule_gt0.
    rewrite lte_fin; apply: mulr_gt0; last by apply: exprn_gt0; lra.
    rewrite /structure_small_cone_constant invr_gt0; apply: mulr_gt0 => //.
    by apply: exprn_gt0; rewrite ltr0n.
  rewrite hphiYY hG2a' (allard_ball_restriction_density hca).
  by apply: lt_trans hda; rewrite lte_fin invr_gt0 ltr0Sn.
have hcrit : is_structure_small_cone_density_criterion k phi (Y j).
  have hsub : Y j `\` [set a | structure_small_cone_density_at k phi (Y j) a]
      `<=` ~` G1 `|` (Y j `\` G2).
    move=> a [hYa hna]; apply: contrapT=> hn; apply: hna.
    apply: hpoint=> //.
    - by apply: contrapT=> h; apply: hn; left.
    - by apply: contrapT=> h; apply: hn; right; split.
  have h1 : phi (~` G1) = 0%E.
    by apply: (measure_null_subset hm _ hae); exact: subIsetr.
  have h2 : phi (Y j `\` G2) = 0%E.
    apply: (measure_null_subset hm _ hG2)=> x [hx hx'].
    by split=> //; exact: hYb.
  apply/le_anti/andP; split; last exact: measure_nonnegative hphi.1 _.
  by have := measure_binary_cover hphi.1 hsub; rewrite h1 h2 adde0.
have [[_ [S [hS hAE]]] _] := @federer_3_3_17 R n k hkn phi (Y j) hphi hphiY
  hcrit.
have hYS : Y j `\` S `<=` Y j by move=> x [].
have hmuYS : mu (Y j `\` S) = 0%E.
  have h : phi (Y j `\` S) = 0%E := hAE.
  by move: h; rewrite /phi /measure_restrict setIidr.
split; last first.
  apply: le_lt_trans (allard_stratum_hausdorff_bound (@subset_refl _ (Y j))) _.
  apply: lte_mul_pinfty; [by rewrite lee_fin | by [] |].
  exact: allard_stratum_finite.
split; first exact: hHm.
by exists S; split=> //; exact: (allard_stratum_null hYS).1.
Qed.

(** Source for [allard_strata_cover]: every x with 0 < Θ^{*k}(mu, x) < ∞
    lies in some Y_j. Supporting lemma. *)
Lemma allard_strata_cover (x : RnM) :
  (0 < upper_metric_density k mu x < +oo)%E -> exists j, Y j x.
Proof.
move=> /andP [h0 hoo].
have hf : upper_metric_density k mu x \is a fin_num.
  by rewrite ge0_fin_numE; [exact: hoo | exact: ltW h0].
pose t := fine (upper_metric_density k mu x).
have ht : upper_metric_density k mu x = t%:E by rewrite fineK.
have ht0 : 0 < t by rewrite -lte_fin -ht.
have ht1 : 0 <= t + 1 by lra.
have [j [hj1 hj2 hj3]] := @allard_natural_bound R (mdist (0 : RnM) x) t (t + 1)
  (mdist_ge0 _ _) ht0 ht1.
exists j; split; first by rewrite /metric_closed_ball /=.
rewrite ht !lte_fin hj2 /=.
by apply: lt_le_trans hj3; lra.
Qed.

(** Source for [allard_2_8_5_a]: Allard 2.8(5), p. 428, in the corrected
    form of rem:2.8(5): every compact subset of
    {x : a < Θ^{*k}(mu, x) < b} is (H^k, k) rectifiable whenever
    0 < a < b < ∞. Such a set lies in some Y_j. The conclusion is Allard's
    rectifiability of AllardRectifiabilityEquivalence.v, equivalent to
    Federer's (H^k, k) rectifiability of 3.2.14 for k ≤ n
    ([measure_rectifiable_allard_rectifiable]). Direct formalisation. *)
Theorem allard_2_8_5_a (a b : R) (K : set RnM) :
  0 < a -> a < b -> compact K ->
  K `<=` [set x | (a%:E < upper_metric_density k mu x < b%:E)%E] ->
  is_allard_rectifiable k K.
Proof.
move=> ha hab hK hKs.
apply: (@measure_rectifiable_allard_rectifiable R n k K hkn).
have [r hr] := @allard_compact_origin_ball R n K hK.
have [j [hj1 hj2 hj3]] := @allard_natural_bound R r%:R a b (ler0n _ _) ha
  (ltW (lt_trans ha hab)).
have hKY : K `<=` Y j.
  move=> x hx; have /andP [hxa hxb] := hKs x hx.
  split.
    have := hr x hx; rewrite /metric_closed_ball /= => h.
    exact: le_trans h hj1.
  apply/andP; split; first by apply: lt_trans hxa; rewrite lte_fin.
  by apply: lt_le_trans hxb _; rewrite lee_fin.
have [hc hf] := allard_stratum_rectifiable j.
split; first exact: countably_measure_rectifiable_subset hKY hc.
exact: le_lt_trans (measure_mono hHm hKY) hf.
Qed.

(** Source for [allard_2_8_5_b]: Allard 2.8(5), p. 428: the set
    {x : 0 < Θ^{*k}(mu, x) < ∞} is countably (H^k, k) rectifiable in the
    sense of Federer 3.2.14, p. 251, as a subset of the union of the sets
    Y_j. Direct formalisation. *)
Theorem allard_2_8_5_b :
  is_countably_measure_m_rectifiable HK k
    [set x | (0 < upper_metric_density k mu x < +oo)%E].
Proof.
have hU := @countably_measure_rectifiable_countable_union R RnM nat HK k
  [set: nat] (fun j => Y j) hHm (countableP _)
  (fun j _ => (allard_stratum_rectifiable j).1).
apply: countably_measure_rectifiable_subset hU=> x /allard_strata_cover [j hj].
by exists j.
Qed.

(** Source for [allard_infinite_density_null]: Allard 2.8(5), p. 428, and
    Federer 2.10.19(3), p. 181: H^k{x : Θ^{*k}(mu, x) = ∞} = 0. On B(0, j),
    t H^k(Z ∩ B(0, j)) ≤ mu(B(0, j + 1)) for every t > 0
    ([finite_upper_density_hausdorff_bound]). Supporting lemma. *)
Lemma allard_infinite_density_null :
  HK [set x | upper_metric_density k mu x = +oo%E] = 0%E.
Proof.
pose Z := [set x | upper_metric_density k mu x = +oo%E].
have hZ (j : nat) : HK (Z `&` cball j) = 0%E.
  have [hpm hpb hpf] := allard_ball_restriction_facts j.
  have hfn : psi j setT \is a fin_num.
    by rewrite ge0_fin_numE; [exact: hpf | exact: measure_nonnegative hpm _].
  apply: (@extended_null_from_bounded_multiples R _ (fine (psi j setT))).
    exact: measure_nonnegative hHm _.
  move=> t ht.
  have hB := @finite_upper_density_hausdorff_bound R RnM k (psi j)
    (Z `&` cball j) t hpm hpb hpf ht.
  have hB' : (HK (Z `&` cball j) <= t^-1%:E * psi j (Z `&` cball j))%E.
    apply: hB=> x [hx hc].
    by rewrite (allard_ball_restriction_density hc) hx ltry.
  have ht' : (0 <= t%:E :> \bar R)%E by rewrite lee_fin ltW.
  apply: le_trans (lee_wpmul2l ht' hB') _.
  rewrite muleA -EFinM (mulfV (lt0r_neq0 ht)) mul1e fineK //.
  by apply: (measure_mono hpm)=> x.
apply: (measure_null_subset hHm _ (measure_null_countable_union hHm
  (countableP [set: nat]) (N := fun j => Z `&` cball j) (fun j _ => hZ j))).
move=> x hx; exists (Num.bound (mdist (0 : RnM) x))=> //; split=> //.
rewrite /metric_closed_ball /=; exact: ltW (archi_boundP (mdist_ge0 _ _)).
Qed.

(** Source for [allard_piece_disjoint]: the sets
    D_j = Y_j ~ (Y_0 ∪ ... ∪ Y_{j-1}) are disjoint. Supporting lemma. *)
Lemma allard_piece_disjoint (i j : nat) (x : RnM) :
  i != j -> piece i x -> piece j x -> False.
Proof.
move=> hij [hi hni] [hj hnj].
have [hlt|hlt|heq] := ltngtP i j.
- by apply: hnj; exists i.
- by apply: hni; exists j.
- by rewrite heq eqxx in hij.
Qed.

(** Source for [allard_piece_cover]: every point of Y_{j0} lies in D_j for
    the least j with x ∈ Y_j. Supporting lemma. *)
Lemma allard_piece_cover (x : RnM) (j0 : nat) : Y j0 x -> exists j, piece j x.
Proof.
move=> hx.
have hex : exists j, `[< Y j x >] by exists j0; exact/asboolP.
case: (ex_minnP hex)=> j /asboolP hj hmin.
exists j; split=> // -[i hi hYi].
by have := hmin i (asboolT hYi); rewrite leqNgt hi.
Qed.

(** Source for [allard_piece_measurable]: D_j is measurable for every
    measure for which each Y_i is measurable (Federer 2.1.3, p. 55).
    Supporting lemma. *)
Lemma allard_piece_measurable (nu : set RnM -> \bar R) (j : nat) :
  is_measure nu -> (forall i, measure_measurable nu (Y i)) ->
  measure_measurable nu (piece j).
Proof.
move=> hnu hY; apply: (measure_measurable_difference hnu (hY j)).
apply: (measure_measurable_countable_union hnu (countableP _))=> i _.
exact: hY.
Qed.

(** Source for [allard_piece_density]: Allard 2.8(5), p. 428: with
    nu = mu ⌞ D_j, H^k ⌞ Θ^k(nu, ·) = nu, and Θ^k(nu, x) = g(x) for H^k
    almost all x ∈ D_j, where nu = (H^k ⌞ D_j) ⌞ g is the Radon–Nikodym
    representation of Federer 2.9.2, 2.9.5 and 2.9.7, pp. 153–156. The
    density of H^k ⌞ D_j is 1 at H^k almost all points of D_j by
    2.8(4)(a) ([measure_rectifiable_density_characteristic]); Federer 2.9.8
    ([allard_relative_derivate_metric_density_one]) and 2.10.19
    ([allard_carrier_metric_density_identification]) conclude. Supporting
    lemma. *)
Lemma allard_piece_density (j : nat) (D : set RnM) :
  D `<=` Y j -> measure_measurable mu D -> measure_measurable HK D ->
  exists g : RnM -> R, (forall x, 0 <= g x) /\
  is_measure_density HK (@metric_density R RnM k (measure_restrict mu D))
    (measure_restrict mu D) /\
  measure_almost_everywhere (measure_restrict HK D) [set x |
    partial_function_graph
      (@metric_density R RnM k (measure_restrict mu D)) x (g x)%:E].
Proof.
move=> hDY hDm hDH.
pose lam := measure_restrict HK D.
pose nu := measure_restrict mu D.
have [hYc hYf] := allard_stratum_rectifiable j.
have hDf : (HK D < +oo)%E := le_lt_trans (measure_mono hHm hDY) hYf.
have hDmf : (mu D < +oo)%E :=
  le_lt_trans (measure_mono hm hDY) (allard_stratum_finite j).
have hlm : is_measure lam := measure_restrict_is_measure hHm _.
have hnm : is_measure nu := measure_restrict_is_measure hm _.
have hlb : is_borel_regular_measure lam :=
  borel_regular_finite_measurable_restriction hHm hHb hDH hDf.
have hnb : is_borel_regular_measure nu :=
  borel_regular_finite_measurable_restriction hm hb hDm hDmf.
have hlf : (lam setT < +oo)%E by rewrite /lam /measure_restrict setIT.
have hnf : (nu setT < +oo)%E by rewrite /nu /measure_restrict setIT.
have hac : is_absolutely_continuous_measure nu lam.
  move=> A hA; apply/(@allard_stratum_null j (D `&` A) _).2 => //.
  by move=> x [hx _]; exact: hDY.
have [g [hg [hgd hgae]]] := @allard_finite_absolute_continuous_density R n lam
  nu hlm hlb hlf hnm hnb hnf hac.
have hld : is_derivation_measure lam.
  by split=> // A _; exact: le_lt_trans (measure_mono hlm (@subsetT _ A)) hlf.
have hone : measure_almost_everywhere lam
    [set x | partial_function_graph (@metric_density R RnM k lam) x 1%E].
  have hch := @measure_rectifiable_density_characteristic R n k setT (D)
    hDH (conj (countably_measure_rectifiable_subset hDY hYc) hDf).
  apply: (measure_null_subset hHm _ hch)=> x [hx hn]; split=> // h.
  have h' : partial_function_graph (@metric_density R RnM k lam) x
    (if `[< D x >] then 1%E else 0%E) := h.
  by apply: hn; rewrite (asboolT hx) in h'.
have hthe : measure_almost_everywhere lam
    [set x | partial_function_graph (@metric_density R RnM k nu) x (g x)%:E].
  apply: (measure_almost_everywhere_mono hlm _
    (measure_almost_everywhere_and hlm hgae hone))=> x [hx1 hx2].
  exact: (@allard_relative_derivate_metric_density_one R RnM k lam nu x (g x)
    hld hnm (hg x) hx1 hx2).
have hid := @allard_carrier_metric_density_identification R RnM k nu (D)
  g hnm hnb hnf hDH hg hgd hthe.
by exists g.
Qed.

(** Source for [allard_spherical_null]: Federer 2.10.6, p. 171:
    H^k ≤ S^k, hence S^k null sets are H^k null. Supporting lemma. *)
Lemma allard_spherical_null (S : set RnM) :
  @spherical_measure R RnM k S = 0%E -> HK S = 0%E.
Proof.
move=> h; apply/le_anti/andP; split; last exact: measure_nonnegative hHm _.
by rewrite -h; exact: hausdorff_measure_le_spherical_measure.
Qed.

(** Source for [allard_piece_agreement]: Allard 2.8(5), p. 428: for a mu
    measurable D ⊆ Y_j with Θ^k(mu ⌞ D, x) = g(x) for H^k almost all
    x ∈ D, Θ^k(mu ⌞ D, ·) agrees H^k almost everywhere with the extension
    by zero of Θ^k(mu, ·) from D. Off D this is Federer 2.10.19(4), p. 181.
    On D, Θ^k(mu ⌞ (B(0, j + 1) ~ D), x) = 0 for H^k almost all x ∈ D by
    2.10.19(4), and [allard_density_split] gives Θ^k(mu, x) = g(x).
    Supporting lemma. *)
Lemma allard_piece_agreement (j : nat) (D : set RnM) (g : RnM -> R) :
  D `<=` Y j -> measure_measurable mu D ->
  measure_almost_everywhere (measure_restrict HK D) [set x |
    partial_function_graph (@metric_density R RnM k (measure_restrict mu D))
      x (g x)%:E] ->
  measure_almost_equal HK (@metric_density R RnM k (measure_restrict mu D))
    (partial_function_zero_extension zero D (@metric_density R RnM k mu)).
Proof.
move=> hDY hDm hgae.
have hDmf : (mu D < +oo)%E :=
  le_lt_trans (measure_mono hm hDY) (allard_stratum_finite j).
pose W := cball j.+1.
have hWm : measure_measurable mu W.
  apply: (borel_regular_borel_measurable hm hb).
  exact: closed_borel_set (@metric_closed_ball_closed R RnM (0 : RnM) j.+1%:R).
have hWDm : measure_measurable mu (W `\` D) :=
  measure_measurable_difference hm hWm hDm.
have hWDf : (mu (W `\` D) < +oo)%E.
  apply: le_lt_trans (measure_mono hm (fun x (hx : (W `\` D) x) => hx.1)) _.
  exact: hfin (@euclidean_closed_metric_ball_compact R n 0 _).
have h1 := allard_spherical_null
  (@federer_2_10_19_4 R RnM k mu (W `\` D) hm hb hWDm hWDf).
have h2 := allard_spherical_null
  (@federer_2_10_19_4 R RnM k mu D hm hb hDm hDmf).
pose E1 := D `&` ~` [set x | partial_function_graph
  (@metric_density R RnM k (measure_restrict mu D)) x (g x)%:E].
pose E2 := ~` (W `\` D) `\` [set x | partial_function_graph
  (@metric_density R RnM k (measure_restrict mu (W `\` D))) x 0%E].
pose E3 := ~` D `\` [set x | partial_function_graph
  (@metric_density R RnM k (measure_restrict mu D)) x 0%E].
have hE1 : HK E1 = 0%E := hgae.
have hE2 : HK E2 = 0%E := h1.
have hE3 : HK E3 = 0%E := h2.
apply: (measure_null_subset hHm _
  (measure_null_union hHm (measure_null_union hHm hE1 hE2) hE3)).
move=> x hx; apply: contrapT=> hn; apply: hx.
case: (pselect (D x))=> hD.
- have hg1 : partial_function_graph
      (@metric_density R RnM k (measure_restrict mu D)) x (g x)%:E.
    by apply: contrapT=> h; apply: hn; left; left; split.
  have hg2 : partial_function_graph
      (@metric_density R RnM k (measure_restrict mu (W `\` D))) x 0%E.
    apply: contrapT=> h; apply: hn; left; right; split=> //.
    by move=> [_ hnD]; exact: hnD hD.
  have hball : metric_closed_ball x 1 `<=` W :=
    @allard_closed_ball_inside R n x j 1 (hDY x hD).1 (lexx _).
  have hThx := @allard_density_split R n k mu D W x 1 (g x) hm ltr01 hball hg1
    hg2.
  exists (g x)%:E; split=> //.
  by apply/partial_function_zero_extension_graph; left.
- exists 0%E; split.
    by apply: contrapT=> h; apply: hn; right; split.
  by apply/partial_function_zero_extension_graph; right.
Qed.

(** Source for [allard_piece_zero_extension]: Allard 2.8(5), p. 428:
    mu ⌞ D_j = H^k ⌞ f_j, where f_j is the extension by zero of
    Θ^k(mu, ·) from D_j, and f_j agrees H^k almost everywhere with
    Θ^k(mu ⌞ D_j, ·). Supporting lemma. *)
Lemma allard_piece_zero_extension (j : nat) :
  is_measure_density HK
    (partial_function_zero_extension zero (piece j)
      (@metric_density R RnM k mu))
    (measure_restrict mu (piece j)) /\
  measure_almost_equal HK
    (@metric_density R RnM k (measure_restrict mu (piece j)))
    (partial_function_zero_extension zero (piece j)
      (@metric_density R RnM k mu)).
Proof.
have hDY : piece j `<=` Y j by move=> x [].
have hDm := allard_piece_measurable j hm
  (fun i => (allard_stratum_measurable i).1).
have hDH := allard_piece_measurable j hHm
  (fun i => (allard_stratum_measurable i).2).
have [g [_ [hid hgae]]] := allard_piece_density hDY hDm hDH.
have hagr := allard_piece_agreement hDY hDm hgae.
split=> //; apply: (measure_density_almost_equal hHm hid).
exact: hagr.
Qed.

(** Source for [allard_density_graph_ge0]: Θ^k(mu, x) ≥ 0 wherever it
    exists (Federer 2.10.19, p. 181). Supporting lemma. *)
Lemma allard_density_graph_ge0 (x : RnM) y :
  partial_function_graph (@metric_density R RnM k mu) x y ->
  (0 <= (y : \bar R))%E.
Proof.
move=> /metric_density_graph [<- _].
exact: (@metric_densities_nonnegative R RnM k mu x hm).2.
Qed.

(** Source for [allard_density_outside]: Allard 2.8(5), p. 428: outside the
    union of the sets D_j, Θ^{*k}(mu, x) is 0 or ∞; if it is 0, then
    Θ^k(mu, x) = 0 (rem:2.8(3)). Supporting lemma. *)
Lemma allard_density_outside (x : RnM) :
  ~ (\bigcup_(j in [set: nat]) piece j) x ->
  upper_metric_density k mu x <> +oo%E ->
  partial_function_graph (@metric_density R RnM k mu) x 0%E.
Proof.
move=> hU hZ.
apply/(@metric_density_zero_iff_upper_zero R RnM k mu x hm).
have hge := (@metric_densities_nonnegative R RnM k mu x hm).2.
apply/eqP; rewrite eq_le hge andbT leNgt; apply/negP=> hpos.
have hfin' : (0 < upper_metric_density k mu x < +oo)%E.
  by rewrite hpos /= ltey; apply/eqP.
have [j0 hj0] := allard_strata_cover hfin'.
have [j hj] := allard_piece_cover hj0.
by apply: hU; exists j.
Qed.

(** Source for [allard_density_locus]: Allard 2.8(5), p. 428: Θ^k(mu, ·)
    exists and is nonnegative H^k almost everywhere. Exceptional points lie
    in {x : Θ^{*k}(mu, x) = ∞} ([allard_infinite_density_null]) or in the
    null sets of [allard_piece_zero_extension]. Supporting lemma. *)
Lemma allard_density_locus : measure_almost_everywhere HK
  (partial_extended_nonnegative_locus (@metric_density R RnM k mu)).
Proof.
pose Th := @metric_density R RnM k mu.
pose Ej j := piece j `&` ~` partial_function_agreement
  (@metric_density R RnM k (measure_restrict mu (piece j)))
  (partial_function_zero_extension zero (piece j) Th).
have hE j : HK (Ej j) = 0%E.
  have [_ h] := allard_piece_zero_extension j.
  by apply: (measure_null_subset hHm _ h); exact: subIsetr.
have hloc x y : partial_function_graph Th x y ->
    partial_extended_nonnegative_locus Th x.
  by move=> hy; exists y; split=> //; exact: allard_density_graph_ge0 hy.
apply: (measure_null_subset hHm _ (measure_null_union hHm
  allard_infinite_density_null (measure_null_countable_union hHm
  (countableP [set: nat]) (N := Ej) (fun j _ => hE j)))).
move=> x hx; apply: contrapT=> hn; apply: hx.
have hZ : upper_metric_density k mu x <> +oo%E by move=> h; apply: hn; left.
case: (pselect ((\bigcup_(j in [set: nat]) piece j) x))=> [[j _ hj]|hU];
  last exact: hloc _ _ (allard_density_outside hU hZ).
have [y [_ hy]] : partial_function_agreement
    (@metric_density R RnM k (measure_restrict mu (piece j)))
    (partial_function_zero_extension zero (piece j) Th) x.
  by apply: contrapT=> h; apply: hn; right; exists j=> //; split.
case/partial_function_zero_extension_graph: hy=> [[_ hy]|[hnj _]] //.
exact: hloc _ _ hy.
Qed.

(** Source for [allard_2_8_5_c]: Allard 2.8(5), p. 428:
    mu = H^k ⌞ Θ^k(mu, ·). The measures mu and H^k ⌞ Θ^k(mu, ·) agree on
    each D_j ([allard_piece_zero_extension]), mu vanishes outside the union
    of the sets D_j by hypothesis, and H^k ⌞ Θ^k(mu, ·) vanishes there
    because Θ^k(mu, ·) = 0 H^k almost everywhere outside it
    ([allard_density_outside], [allard_infinite_density_null]). Federer
    2.1.3 ([measure_disjoint_local_agreement]) concludes. Direct
    formalisation. *)
Theorem allard_2_8_5_c : is_measure_density HK (@metric_density R RnM k mu) mu.
Proof.
pose Th := @metric_density R RnM k mu.
pose U := \bigcup_(j in [set: nat]) piece j.
have hloc := allard_density_locus.
have hnuT : is_measure (measure_with_density HK Th) :=
  measure_with_density_is_measure hHm hloc.
have hDm j := allard_piece_measurable j hm
  (fun i => (allard_stratum_measurable i).1).
have hDH j := allard_piece_measurable j hHm
  (fun i => (allard_stratum_measurable i).2).
have hDT j : measure_measurable (measure_with_density HK Th) (piece j) :=
  measure_with_density_measurable hHm hloc (hDH j).
have hrestr j : measure_restrict mu (piece j) =
    measure_restrict (measure_with_density HK Th) (piece j).
  have [hd _] := allard_piece_zero_extension j.
  apply/funext=> A.
  rewrite (hd A) /measure_restrict
    (measure_with_density_laws HK Th (piece j `&` A)).
  rewrite /measure_subset_upper_integral; congr (measure_upper_integral HK _).
  apply: partial_function_graph_extensionality=> x y.
  by rewrite setIC; exact: partial_zero_extension_intersection_graph.
have hmu0 : mu (~` U) = 0%E.
  apply: (measure_null_subset hm _ hae)=> x hx hG; apply: hx.
  have [j0 hj0] := allard_strata_cover hG.1.
  have [j hj] := allard_piece_cover hj0.
  by exists j.
have hae0 : measure_almost_equal HK
  (partial_function_zero_extension zero (~` U) Th)
    (partial_function_total (fun _ : RnM => zero)).
  apply: (measure_null_subset hHm _ allard_infinite_density_null)=> x hx.
  apply: contrapT=> hZ; apply: hx.
  exists zero; split=> //.
  apply/partial_function_zero_extension_graph.
  case: (pselect (U x))=> hU.
  - by right; split=> // h; exact: h hU.
  - by left; split=> //; exact: allard_density_outside hU hZ.
have hnuT0 : measure_with_density HK Th (~` U) = 0%E.
  rewrite (measure_with_density_laws HK Th) /measure_subset_upper_integral.
  rewrite (measure_upper_integral_almost_equal hHm hae0).
  exact: measure_upper_extended_zero hHm.
have heq := measure_disjoint_local_agreement hm hnuT (D := [set: nat])
  (P := fun j => piece j) (countableP _) (fun j _ => conj (hDm j) (hDT j))
  (fun i j _ _ hij x hi hj => allard_piece_disjoint hij hi hj) hmu0 hnuT0
  (fun j _ => hrestr j).
have := measure_with_density_laws HK Th.
by rewrite -heq.
Qed.

End Criterion.
