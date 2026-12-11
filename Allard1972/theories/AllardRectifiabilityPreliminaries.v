(** Allard (1972), 2.8(1)–(3), printed pp. 427–428; blueprint al:2.8(1),
    al:2.8(2) and rem:2.8(3). Let U be an open subset of R^n. We use the
    metric space metric_subset U, so a Borel regular measure on U is a
    function on subsets of set_type U, and there is no extension to an
    unlimited ambient measure. Hausdorff measure on U is its intrinsic
    metric Hausdorff measure. The densities are the existing
    [metric_ball_density], [upper_metric_density], [lower_metric_density] and
    [metric_density] on that metric subspace; in particular their denominator
    is alpha(k)*r^k, with alpha(k) = [euclidean_unit_ball_volume R k]. The
    corresponding spherical-to-Hausdorff transfer uses
    [hausdorff_measure_le_spherical_measure] on the same subspace.

    The definition [allard_approximate_tangent_cone] retains Allard's
    intersection over S ⊆ U and uses mu restricted to U \ S. Since an open
    subspace is not a vector space, this local definition is not obtained by
    applying Federer's ambient [measure_approximate_tangent_cone] directly.
    Existing Allard declarations [locally_rectifiable_density_ae] and
    [set_approximate_tangent_plane_ae] prove density one and approximate
    tangent planes for locally rectifiable sets; they are not reproved here.

    Theorems [allard_2_8_2_a]–[allard_2_8_2_c] preserve the hypotheses of
    Allard 2.8(2)(a)–(c): A ⊆ U and 0 < t throughout, Borel regularity of mu,
    mu(U) finite only in (b), and A mu measurable with mu(A) finite only in
    (c). The measure and Borel hull conditions remain separate, following the
    public Federer interfaces. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm InnerMetric PartialFunctionUP MeasureUP
  MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  BorelRegularMeasureUP MetricSubsetBackground MetricClosedBalls MetricDensities TangentConeUP
  HausdorffMeasure HausdorffMetricSubset HausdorffSphericalComparison
  SphericalMetricDensityTheorems HausdorffUpperMetricDensity
  FiniteUpperDensityHausdorffBound EuclideanBallVolume HausdorffClosedCoverAgreement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section Preliminaries.
Variable R : realType.
Variables n k : nat.
Local Notation RnM := (inner_metric_space (@euclidean_inner_productP R n)).

(** Source for [allard_hausdorff_measure_preimage]: Allard 2.8(1), p. 427:
    for A ⊆ U, intrinsic Hausdorff measure on U agrees with ambient Hausdorff
    measure because covering diameters are unchanged. The proof applies
    [hausdorff_metric_subset_preimage] and simplifies U ∩ A. Supporting
    convention lemma. *)
Lemma allard_hausdorff_measure_preimage (U A : set RnM) :
  let Y := [the metricType R of metric_subset U] in
  A `<=` U ->
  @hausdorff_measure R Y k
    ((fun x : Y => (val x : RnM)) @^-1` A) = @hausdorff_measure R RnM k A.
Proof.
move=> /= hAU.
rewrite (@hausdorff_metric_subset_preimage R RnM U A k).
have -> : U `&` A = A.
  apply/seteqP; split; first by move=> x [_ hx].
  by move=> x hx; split=> //; exact: hAU x hx.
by [].
Qed.

(** Source for [allard_2_8_1_borel_regular]: Allard 2.8(1), p. 427: H^k is
    a Borel regular measure on U. The proof applies Federer 2.10.2(1),
    p. 171 ([hausdorff_measure_is_measure] and
    [hausdorff_measure_borel_regular]) on metric_subset U. Direct
    formalisation. *)
Theorem allard_2_8_1_borel_regular (U : set RnM) :
  is_measure (@hausdorff_measure R [the metricType R of metric_subset U] k) /\
  is_borel_regular_measure (@hausdorff_measure R [the metricType R of metric_subset U] k).
Proof.
split; first exact: hausdorff_measure_is_measure.
exact: hausdorff_measure_borel_regular.
Qed.

(** Source for [allard_metric_ball_density_formula]: Allard 2.8(1)–(2),
    pp. 427–428, and Federer 2.10.19, p. 181: the normalised density quotient
    on U is mu(B(a,r))/(alpha(k)r^k), with alpha(k) the k dimensional
    Lebesgue measure of the unit ball of R^k
    ([euclidean_unit_ball_volume R k]). This restates the definition without
    extending mu beyond its metric subspace. Direct formalisation. *)
Lemma allard_metric_ball_density_formula (U : set RnM)
    (mu : set [the metricType R of metric_subset U] -> \bar R)
    (a : [the metricType R of metric_subset U]) (r : R) :
  @metric_ball_density R [the metricType R of metric_subset U] k mu a r =
  mu (metric_closed_ball a r)/(euclidean_unit_ball_volume R k*r^+k)%:E.
Proof. by []. Qed.

(** Source for [allard_approximate_tangent_cone]: Allard 2.8(3), p. 428;
    blueprint al:2.8(1) and rem:2.8(3): Tan^k(mu,a) is the intersection of
    Tan(S,a) over S ⊆ U for which the k density of mu restricted to U\S at a
    is zero. The pointwise formula expresses the intersection. Density is
    taken in metric_subset U, while Tan(S,a) is the ordinary tangent cone in
    the ambient Euclidean vector space. Definition. *)
Definition allard_approximate_tangent_cone (U : set RnM)
    (mu : set [the metricType R of metric_subset U] -> \bar R)
    (a : [the metricType R of metric_subset U]) : set RnM :=
  [set v | forall S : set RnM, S `<=` U ->
    partial_function_graph
      (@metric_density R [the metricType R of metric_subset U] k
        (measure_restrict mu
          ((fun x : [the metricType R of metric_subset U] => (val x : RnM))
            @^-1` (U `\` S)))) a 0%E ->
    norm_tangent_cone (inner_norm (@euclidean_inner_productP R n)) S (val a) v].

(** Source for [allard_2_8_2_a]: Allard 2.8(2)(a), p. 428; Federer
    2.10.19(1), p. 181: if the strict upper k density of a Borel regular mu
    on an open U is below t at every point of A ⊆ U, then
    mu(A) <= 2^k*t*H^k(A). The proof applies
    [hausdorff_upper_metric_density_bound] on metric_subset U. Direct
    formalisation. *)
Theorem allard_2_8_2_a (U A : set RnM)
    (mu : set [the metricType R of metric_subset U] -> \bar R) (t : R) :
  let Y := [the metricType R of metric_subset U] in
  let AU := (fun x : Y => (val x : RnM)) @^-1` A in
  open U -> A `<=` U -> is_measure mu -> is_borel_regular_measure mu ->
  (0 < t)%R -> (forall x, AU x -> @upper_metric_density R Y k mu x < t%:E) ->
  mu AU <= ((2 : R)^+k*t)%:E * @hausdorff_measure R Y k AU.
Proof.
move=> /= _ _ hMu hReg ht hDensity.
exact: hausdorff_upper_metric_density_bound hMu (borel_regular_is_regular hMu hReg) ht hDensity.
Qed.

(** Source for [allard_2_8_2_b]: Allard 2.8(2)(b), p. 428; Federer
    2.10.19(3), p. 181: if mu(U) is finite, Borel regular mu has strict upper
    k density above t along A ⊆ U, and 0 < t, then t*H^k(A) <= mu(A). The
    hypotheses on A and U are unchanged. The public
    [finite_upper_density_hausdorff_bound] supplies the Borel-hull and open
    approximation argument, after which multiplication by t gives the stated
    comparison. Direct formalisation. *)
Theorem allard_2_8_2_b (U A : set RnM)
    (mu : set [the metricType R of metric_subset U] -> \bar R) (t : R) :
  let Y := [the metricType R of metric_subset U] in
  let AU := (fun x : Y => (val x : RnM)) @^-1` A in
  open U -> A `<=` U -> is_measure mu -> is_borel_regular_measure mu ->
  mu setT < +oo -> (0 < t)%R ->
  (forall x, AU x -> t%:E < @upper_metric_density R Y k mu x) ->
  t%:E * @hausdorff_measure R Y k AU <= mu AU.
Proof.
move=> /= _ _ hMu hReg hFinite ht hDensity.
have hLower := @finite_upper_density_hausdorff_bound R
  [the metricType R of metric_subset U] k mu _ t hMu hReg hFinite ht hDensity.
have htE : 0 <= t%:E by rewrite lee_fin; exact: ltW ht.
have hBound := lee_wpmul2l htE hLower.
rewrite muleA -EFinM mulfV ?gt_eqF // mul1e in hBound.
exact: hBound.
Qed.

(** Source for [allard_2_8_2_c]: Allard 2.8(2)(c), p. 428; Federer
    2.10.19(4), p. 181: if A ⊆ U is mu measurable with mu(A) finite, then the
    k density of mu restricted to A vanishes at H^k almost every point of
    U\A. The theorem first gives the conclusion for spherical measure, then
    uses H^k <= S^k on the same exceptional subset of metric_subset U. The
    ambient measure of U is not required to be finite. Direct formalisation. *)
Theorem allard_2_8_2_c (U A : set RnM)
    (mu : set [the metricType R of metric_subset U] -> \bar R) :
  let Y := [the metricType R of metric_subset U] in
  let AU := (fun x : Y => (val x : RnM)) @^-1` A in
  open U -> A `<=` U -> is_measure mu -> is_borel_regular_measure mu ->
  measure_measurable mu AU -> mu AU < +oo ->
  measure_almost_everywhere_on (@hausdorff_measure R Y k) (~` AU)
    [set x | partial_function_graph
      (@metric_density R Y k (measure_restrict mu AU)) x 0%E].
Proof.
move=> /= _ _ hMu hReg hMeasurable hFinite.
pose Y := [the metricType R of metric_subset U].
pose AU := (fun x : Y => (val x : RnM)) @^-1` A.
pose Good : set Y := [set x | partial_function_graph
  (@metric_density R Y k (measure_restrict mu AU)) x 0%E].
have hSpherical := @federer_2_10_19_4 R Y k mu AU hMu hReg hMeasurable hFinite.
have hH : is_measure (@hausdorff_measure R Y k) := @hausdorff_measure_is_measure R Y k.
apply/eqP; rewrite eq_le (measure_nonnegative hH) andbT.
have hle := @hausdorff_measure_le_spherical_measure R Y k ((~` AU) `\` Good).
by apply: le_trans hle _; rewrite hSpherical.
Qed.
End Preliminaries.
