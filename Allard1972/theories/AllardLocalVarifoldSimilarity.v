(** Allard (1972), 3.2(2), 3.5 and 4.12(1), pp. 430–431 and 442. Images of
    varifolds in an open set under a similarity x ↦ c (x − a) of R^n with
    c > 0, as used in Menne (2010), proof of 3.2, p. 379 ("using isometries
    and homotheties"). The similarity multiplies distances by c, hence
    H^k(f[A]) = c^k H^k(A), and it does not change approximate tangent planes:
    Tan^k(H^k⌞f[E], f(x)) = Tan^k(H^k⌞E, x). Hence f carries v(E) to
    c^k f_♮ v(E) = v(f[E]), where f_♮(x, S) = (f(x), S) (Allard 3.2(2) and
    3.5(3) for similarities). For a varifold V in U and U' = f[U] the image
    V' = c^k f_♮ V is a varifold in U', it is integral if V is, its weight is
    ‖V'‖(A) = c^k ‖V‖(f^{-1}[A]), and its total first variation satisfies
    ‖δV'‖(G) ≤ c^{k-1} ‖δV‖(f^{-1}[G]) for open G ⊆ U' (Allard 4.12(1)).
    The varifolds in U are the measures on the subspace of G_k(R^n) over U
    ([allard_local_varifold]); f_♮ is a map between these subspaces. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealNormUP NormMetric HilbertFormCompactness MetricClosedBalls MeasureUP MeasureBasic
  MeasureRestriction EuclideanBallVolume HausdorffMeasure HausdorffLipschitzImages LipschitzUP
  MetricDensities MetricDensityZero PartialFunctionUP TangentConeUP MeasureApproximateTangentUP
  RectifiableSetUP FiniteMeasureRectifiableImages MeasurePushforward MeasureScaleIntegral
  RadonMeasureUP RadonProperPushforward MetricSubsetBackground OpenSubspaceMeasure
  HomeomorphismUP EquivariantPushforward DaniellSpacePushforward CompactSupportFunctionUP
  NonnegativeSum NonnegativeSumScale NormMetricScaleContinuity MeasureFamilySupremum
  MeasureFamilySupremumUP ExtendedRealBoundsUP Hom NormDifferentialUP NormClassOneUP
  NormRegularity NormRegularityOperations NormOpenDomainLaws.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardSetVarifold AllardWeakTopology AllardImageVarifold AllardVarifoldScalings
  AllardVarifoldBlowup AllardFirstVariation AllardFirstVariationFunctional
  AllardFirstVariationAffineAction AllardFirstVariationDilation AllardRadialTranslation
  AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [allard_hausdorff_similarity]: Federer 2.10.11, p. 176,
    applied to a similarity and its inverse: if f multiplies distances by
    c > 0 and is a bijection, then H^m(f[A]) = c^m H^m(A). Supporting
    lemma. *)
Lemma allard_hausdorff_similarity (R : realType) (X : metricType R) (f g : X -> X) (c : R)
    (m : nat) :
  0 < c -> cancel f g -> cancel g f -> (forall x y, mdist (f x) (f y) = c * mdist x y) ->
  forall A, @hausdorff_measure R X m (f @` A) = ((c ^+ m)%:E * @hausdorff_measure R X m A)%E.
Proof.
move=> positive_c fg gf distance A.
have positive_ci : 0 < c^-1 by rewrite invr_gt0.
have lipschitz_f : is_metric_lipschitz_bound setT f c.
  by split; [exact: ltW | move=> x y _ _; rewrite distance].
have lipschitz_g : is_metric_lipschitz_bound setT g c^-1.
  split; first exact: ltW.
  move=> x y _ _; have := distance (g x) (g y); rewrite !gf=> ->.
  by rewrite mulrA mulVf ?gt_eqF // mul1r.
have forward :=
  @hausdorff_positive_lipschitz_image_bound R X X f c m positive_c lipschitz_f A.
have backward := @hausdorff_positive_lipschitz_image_bound R X X g c^-1 m positive_ci
  lipschitz_g (f @` A).
have image : g @` (f @` A) = A.
  apply/seteqP; split=> x.
  - by move=> [_ [y hy <-] <-]; rewrite fg.
  - by move=> hx; exists (f x); [exists x | rewrite fg].
rewrite image in backward.
have power_positive : 0 < c ^+ m := exprn_gt0 m positive_c.
have scale_nonnegative : (0 <= (c ^+ m)%:E)%E by rewrite lee_fin ltW.
have lower := lee_wpmul2l scale_nonnegative backward.
rewrite muleA -EFinM -exprMn mulfV ?gt_eqF // expr1n mul1e in lower.
by apply/eqP; rewrite eq_le forward lower.
Qed.

Section EuclideanSimilarity.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation NM := (real_norm_metric_space hN).
Local Notation HK := (@hausdorff_measure R X k).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation tau mu := (@approximate_tangent_plane R n k mu).
Variables (c : R) (a : E).
Hypothesis positive_c : 0 < c.

(** Source for [allard_similarity]: the map x ↦ c (x − a) of R^n; with
    c = r^{-1} it is Menne's η_{a,r} (Menne 2010, p. 373). Definition. *)
Definition allard_similarity (x : E) : E := c *: (x - a).

(** Source for [allard_similarity_inverse]: the inverse y ↦ a + c^{-1} y.
    Definition. *)
Definition allard_similarity_inverse (y : E) : E := a + c^-1 *: y.

(** Source for [allard_bundle_similarity]: f_♮(x, S) = (f(x), S), the map of
    G_k(R^n) induced by the similarity f, whose differential c·1 does not
    change planes (Allard 3.2(2)). Definition. *)
Definition allard_bundle_similarity (z : GB) : GB := (allard_similarity z.1, z.2).

Local Notation f := allard_similarity.
Local Notation g := allard_similarity_inverse.

Lemma allard_similarityK : cancel f g.
Proof.
move=> x; rewrite /allard_similarity /allard_similarity_inverse scalerA mulVf ?gt_eqF //.
by rewrite scale1r addrC subrK.
Qed.

Lemma allard_similarity_inverseK : cancel g f.
Proof.
move=> y; rewrite /allard_similarity /allard_similarity_inverse addrAC subrr add0r scalerA.
by rewrite mulfV ?gt_eqF // scale1r.
Qed.

Lemma allard_similarityB (x y : E) : f x - f y = c *: (x - y).
Proof. by rewrite /allard_similarity -scalerBr opprB addrA subrK. Qed.

Lemma allard_similarity_distance (x y : X) :
  mdist (f x : X) (f y : X) = c * mdist x y.
Proof.
by rewrite !inner_metric_distanceE allard_similarityB inner_normZ gtr0_norm.
Qed.

Lemma allard_similarity_norm_distance (x y : NM) :
  mdist (f x : NM) (f y : NM) = c * mdist x y.
Proof.
by rewrite !real_norm_metric_distanceE allard_similarityB inner_normZ gtr0_norm.
Qed.

Lemma allard_similarity_image (A : set E) : f @` A = g @^-1` A.
Proof.
apply/seteqP; split=> y.
- by move=> [x hx <-]; rewrite /= allard_similarityK.
- by move=> hy; exists (g y); [exact: hy | exact: allard_similarity_inverseK].
Qed.

(** Source for [allard_similarity_hausdorff]: H^k(f[A]) = c^k H^k(A),
    Federer 2.10.11, p. 176. Supporting lemma. *)
Lemma allard_similarity_hausdorff (A : set X) :
  HK (f @` A) = ((c ^+ k)%:E * HK A)%E.
Proof.
exact: (@allard_hausdorff_similarity R X f g c k positive_c allard_similarityK
  allard_similarity_inverseK allard_similarity_distance A).
Qed.

Lemma allard_similarity_closed_ball (x : NM) (rho : R) :
  f @^-1` metric_closed_ball (f x : NM) (c * rho) = metric_closed_ball x rho.
Proof.
apply/seteqP; split=> y; rewrite /metric_closed_ball /= allard_similarity_norm_distance;
  by rewrite ler_pM2l.
Qed.

(** Source for [allard_similarity_ball_density]: the normalised ball
    masses of Federer 2.10.19, p. 181, of a measure ν with
    ν(f[A]) = c^k μ(A) are those of μ at the corresponding radius.
    Supporting lemma. *)
Lemma allard_similarity_ball_density (mu nu : set NM -> \bar R) (x : NM) (rho : R) :
  0 < rho -> (forall A, nu (f @` A) = ((c ^+ k)%:E * mu A)%E) ->
  metric_ball_density k nu (f x) (c * rho) = metric_ball_density k mu x rho.
Proof.
move=> rho_positive scaling.
have ball : metric_closed_ball (f x : NM) (c * rho) = f @` metric_closed_ball x rho.
  rewrite allard_similarity_image; apply/seteqP; split=> y; rewrite /metric_closed_ball /=;
    have := allard_similarity_norm_distance x (g y);
    rewrite allard_similarity_inverseK=> ->; by rewrite ler_pM2l.
rewrite /metric_ball_density ball scaling exprMn.
have alpha_positive := (euclidean_unit_ball_volumeE R k).2.
have power_positive : 0 < c ^+ k := exprn_gt0 k positive_c.
have rho_power : 0 < rho ^+ k := exprn_gt0 k rho_positive.
rewrite !inver !gt_eqF ?mulr_gt0 // -muleA muleCA -EFinM.
congr (_ * _%:E)%E.
by rewrite mulrCA invfM mulrA mulfV ?gt_eqF ?mul1r.
Qed.

Lemma allard_similarity_inverse_image (A : set E) : g @` A = f @^-1` A.
Proof.
apply/seteqP; split=> x.
- by move=> [y hy <-]; rewrite /= allard_similarity_inverseK.
- by move=> hx; exists (f x); [exact: hx | exact: allard_similarityK].
Qed.

(** Source for [allard_similarity_zero_density]: if ν(f[A]) = c^k μ(A)
    for all A and Θ^k(ν, f(x)) = 0, then Θ^k(μ, x) = 0, Federer 2.10.19,
    p. 181. Supporting lemma. *)
Lemma allard_similarity_zero_density (mu nu : set NM -> \bar R) (x : NM) :
  is_measure mu -> is_measure nu -> (forall A, nu (f @` A) = ((c ^+ k)%:E * mu A)%E) ->
  partial_function_graph (metric_density k nu) (f x) 0%E ->
  partial_function_graph (metric_density k mu) x 0%E.
Proof.
move=> measure_mu measure_nu scaling zero.
apply/(@metric_density_zero_iff_upper_zero R NM k mu x measure_mu).
apply/(@metric_upper_density_zero_iff_small R NM k mu x measure_mu)=> e e_positive.
have upper := (@metric_density_zero_iff_upper_zero R NM k nu (f x) measure_nu).1 zero.
have [d [d_positive small]] :=
  (@metric_upper_density_zero_iff_small R NM k nu (f x) measure_nu).1 upper e e_positive.
exists (c^-1 * d); split; first by rewrite mulr_gt0 ?invr_gt0.
move=> rho /andP [rho_positive rho_small].
rewrite -(allard_similarity_ball_density x rho_positive scaling).
apply: small; apply/andP; split; first exact: mulr_gt0.
by rewrite -ltr_pdivlMl.
Qed.

Local Notation tancone mu x := (measure_approximate_tangent_cone hN mu k x).

(** Source for [allard_similarity_tangent_cone_subset]: the approximate
    tangent cones of Federer 3.2.16, p. 252, satisfy
    Tan^k(H^k⌞A, x) ⊆ Tan^k(H^k⌞f[A], f(x)): the sets of zero density
    correspond under f, and f(y) − f(x) = c (y − x). Supporting lemma. *)
Lemma allard_similarity_tangent_cone_subset (A : set E) (x : E) :
  tancone (measure_restrict HK A) x `<=` tancone (measure_restrict HK (f @` A)) (f x).
Proof.
move=> v hv S' zero'.
have measure_H := @hausdorff_measure_is_measure R X k.
have measure_mu := measure_restrict_is_measure
  (measure_restrict_is_measure measure_H A) (~` (f @^-1` S')).
have measure_nu := measure_restrict_is_measure
  (measure_restrict_is_measure measure_H (f @` A)) (~` S').
have scaling (B : set E) :
    measure_restrict (measure_restrict HK (f @` A)) (~` S') (f @` B) =
    ((c ^+ k)%:E * measure_restrict (measure_restrict HK A) (~` (f @^-1` S')) B)%E.
  rewrite /measure_restrict -allard_similarity_hausdorff; congr HK.
  rewrite !allard_similarity_image; apply/seteqP; split=> y /=;
    by rewrite /preimage /= allard_similarity_inverseK.
have zero := allard_similarity_zero_density measure_mu measure_nu scaling zero'.
have tangent := hv (f @^-1` S') zero.
move=> e e_positive.
pose e0 := Num.min e (e / c).
have e0_positive : 0 < e0 by rewrite lt_min e_positive divr_gt0.
have e0_le_e : e0 <= e by rewrite ge_min lexx.
have e0_le_ec : e0 <= e / c by rewrite ge_min lexx orbT.
have [y [t [Sy [t_positive [near_y near_v]]]]] := tangent e0 e0_positive.
exists (f y), (t / c); split; first exact: Sy.
split; first by rewrite divr_gt0.
rewrite allard_similarityB inner_normZ gtr0_norm // scalerA divfK ?gt_eqF //.
split; last exact: lt_le_trans near_v e0_le_e.
rewrite -ltr_pdivlMl // mulrC.
exact: lt_le_trans near_y e0_le_ec.
Qed.

(** Source for [allard_similarity_measurable]: f maps H^k measurable sets
    to H^k measurable sets (Carathéodory's criterion and the scaling of
    H^k). Supporting lemma. *)
Lemma allard_similarity_measurable (A : set X) :
  measure_measurable HK A -> measure_measurable HK (f @` A).
Proof.
move=> measurable_A T.
have measure_H := @hausdorff_measure_is_measure R X k.
have T_image : T = f @` (g @` T).
  rewrite allard_similarity_image allard_similarity_inverse_image.
  by apply/seteqP; split=> y /=; rewrite allard_similarity_inverseK.
rewrite [in LHS]T_image allard_similarity_hausdorff (measurable_A (g @` T)).
rewrite ge0_muleDr ?(measure_nonnegative measure_H) //.
rewrite -!allard_similarity_hausdorff !allard_similarity_image
  allard_similarity_inverse_image.
by congr (HK _ + HK _)%E; apply/seteqP; split=> y /=; rewrite allard_similarity_inverseK.
Qed.

(** Source for [allard_similarity_rectifiable]: Lipschitz images of
    (H^k, k) rectifiable sets are (H^k, k) rectifiable, Federer 3.2.14,
    p. 252. Supporting lemma. *)
Lemma allard_similarity_rectifiable (A : set X) :
  is_measure_m_rectifiable HK k A -> is_measure_m_rectifiable HK k (f @` A).
Proof.
move=> rectifiable.
apply: (@hausdorff_measure_rectifiable_lipschitz_image R X X k A f _ rectifiable).
exists c; split=> //; split; first exact: ltW.
by move=> x y _ _; rewrite allard_similarity_distance.
Qed.

End EuclideanSimilarity.

Section SimilarityTangents.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation HK := (@hausdorff_measure R X k).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation tau mu := (@approximate_tangent_plane R n k mu).
Local Notation tancone mu x := (measure_approximate_tangent_cone hN mu k x).
Variables (c : R) (a : E).
Hypothesis positive_c : 0 < c.
Local Notation f := (allard_similarity c a).
Local Notation g := (allard_similarity_inverse c a).

Lemma allard_similarity_inverseE (y : E) : allard_similarity c^-1 (- (c *: a)) y = g y.
Proof.
rewrite /allard_similarity /allard_similarity_inverse opprK scalerDr scalerA.
by rewrite mulVf ?gt_eqF // scale1r addrC.
Qed.

(** Source for [allard_similarity_tangent_cone]: Tan^k(H^k⌞f[A], f(x)) =
    Tan^k(H^k⌞A, x), Federer 3.2.16, p. 252, for the similarity f.
    Supporting lemma. *)
Lemma allard_similarity_tangent_cone (A : set E) (x : E) :
  tancone (measure_restrict HK (f @` A)) (f x) = tancone (measure_restrict HK A) x.
Proof.
apply/seteqP; split; last exact: allard_similarity_tangent_cone_subset.
have positive_ci : 0 < c^-1 by rewrite invr_gt0.
have sub := @allard_similarity_tangent_cone_subset R n k c^-1 (- (c *: a)) positive_ci
  (f @` A) (f x).
have image : allard_similarity c^-1 (- (c *: a)) @` (f @` A) = A.
  apply/seteqP; split=> y.
  - by move=> [_ [z hz <-] <-]; rewrite allard_similarity_inverseE allard_similarityK.
  - move=> hy; exists (f y); first by exists y.
    by rewrite allard_similarity_inverseE allard_similarityK.
by rewrite image allard_similarity_inverseE allard_similarityK in sub.
Qed.

(** Source for [allard_similarity_tangent_plane]: Tan^k(H^k⌞f[A], f(x)) = S
    if and only if Tan^k(H^k⌞A, x) = S, for S ∈ G(n, k), Allard 3.5,
    p. 431. Supporting lemma. *)
Lemma allard_similarity_tangent_plane (A : set E) (x : E) (S : GA) :
  partial_function_graph (tau (measure_restrict HK (f @` A))) (f x) S <->
  partial_function_graph (tau (measure_restrict HK A)) x S.
Proof. by rewrite !approximate_tangent_planeE allard_similarity_tangent_cone. Qed.

(** Source for [allard_similarity_set_varifold]: v(f[A])(B) =
    c^k v(A)(f_♮^{-1}[B]) for B ⊆ G_k(R^n), that is v(f[A]) = c^k f_♮# v(A),
    Allard 3.2(2) and 3.5, pp. 430–431. Supporting lemma. *)
Lemma allard_similarity_set_varifold (A : set X) (B : set GB) :
  @set_varifold R n k (f @` A) B =
    ((c ^+ k)%:E * @set_varifold R n k A (allard_bundle_similarity c a @^-1` B))%E.
Proof.
rewrite /set_varifold -(@allard_similarity_hausdorff R n k c a positive_c); congr HK.
apply/seteqP; split=> y.
- move=> [[x hx <-] [S [hS hB]]]; exists x=> //; split=> //.
  by exists S; split=> //; apply/(allard_similarity_tangent_plane A x S).
- move=> [x [hx [S [hS hB]]] <-]; split; first by exists x.
  by exists S; split=> //; apply/(allard_similarity_tangent_plane A x S).
Qed.

End SimilarityTangents.

(** The subspace of G_k(R^n) over an open set is locally compact (as in
    the proof of [allard_6_4_sequential]). *)
Lemma allard_local_bundle_locally_compact (R : realType) (n k : nat)
    (U : set (inner_metric_space (@euclidean_inner_productP R n))) :
  open U -> locally_compact [set: @metric_subset R (grassmann_bundle R n k)
    (@grassmann_bundle_point R n k @^-1` U)].
Proof.
move=> open_U.
have open_pre : open (@grassmann_bundle_point R n k @^-1` U).
  exact: ((continuousP _).1 (@grassmann_bundle_point_continuous R n k) U open_U).
exact: (@pseudometric_open_subspace_locally_compact R (grassmann_bundle R n k)
  (@grassmann_bundle_locally_compact R n k) _ open_pre).
Qed.

Lemma allard_max_scale_bound (R : realType) (c d1 d2 : R) :
  0 <= c -> 0 <= d1 -> 0 <= d2 ->
  Num.max (c * d1) d2 <= (c + 1) * Num.max d1 d2.
Proof.
move=> c0 d10 d20.
have d1m : d1 <= Num.max d1 d2 by rewrite le_max lexx.
have d2m : d2 <= Num.max d1 d2 by rewrite le_max lexx orbT.
rewrite ge_max; apply/andP; split; nra.
Qed.

Section SimilarityMaps.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R n k).
Variables (c : R) (a : E).
Hypothesis positive_c : 0 < c.
Local Notation f := (allard_similarity c a).
Local Notation g := (allard_similarity_inverse c a).
Local Notation fs := (@allard_bundle_similarity R n k c a).

Lemma allard_similarity_continuous : continuous (f : X -> X).
Proof.
apply: (@metric_fixed_lipschitz_continuous R X X _ c (ltW positive_c))=> x y.
by rewrite allard_similarity_distance.
Qed.

Lemma allard_similarity_inverse_continuous : continuous (g : X -> X).
Proof.
have positive_ci : 0 < c^-1 by rewrite invr_gt0.
apply: (@metric_fixed_lipschitz_continuous R X X _ c^-1 (ltW positive_ci))=> x y.
have := @allard_similarity_distance R n c^-1 (- (c *: a)) positive_ci x y.
by rewrite !allard_similarity_inverseE // => ->.
Qed.

Lemma allard_bundle_similarity_distance (z w : GB) :
  mdist (fs z) (fs w) <= (c + 1) * mdist z w.
Proof.
rewrite !grassmann_bundle_distanceE.
have first : mdist (fs z).1 (fs w).1 = c * mdist z.1 w.1.
  exact: (@allard_similarity_distance R n c a positive_c z.1 w.1).
rewrite first.
exact: allard_max_scale_bound (ltW positive_c) (mdist_ge0 _ _) (mdist_ge0 _ _).
Qed.

Lemma allard_bundle_similarity_continuous : continuous fs.
Proof.
apply: (@metric_fixed_lipschitz_continuous R GB GB _ (c + 1)).
  by rewrite addr_ge0 ?ler01 ?ltW.
exact: allard_bundle_similarity_distance.
Qed.

End SimilarityMaps.

Section SimilarityHomeomorphism.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R n k).
Variables (c : R) (a : E).
Hypothesis positive_c : 0 < c.
Local Notation f := (allard_similarity c a).
Local Notation g := (allard_similarity_inverse c a).
Local Notation fs := (@allard_bundle_similarity R n k c a).

Lemma allard_bundle_similarity_homeomorphism :
  is_homeomorphism_with_inverse fs (@allard_bundle_similarity R n k c^-1 (- (c *: a))).
Proof.
have positive_ci : 0 < c^-1 by rewrite invr_gt0.
have inverse z : @allard_bundle_similarity R n k c^-1 (- (c *: a)) z = (g z.1, z.2).
  by rewrite /allard_bundle_similarity allard_similarity_inverseE.
split.
- exact: allard_bundle_similarity_continuous.
- exact: (@allard_bundle_similarity_continuous R n k c^-1 (- (c *: a)) positive_ci).
- by move=> [x S]; rewrite inverse /= allard_similarityK.
- by move=> [x S]; rewrite /allard_bundle_similarity /= allard_similarity_inverseE //
    allard_similarity_inverseK.
Qed.

Lemma allard_bundle_similarity_injective : injective fs.
Proof.
exact: can_inj (homeomorphism_left_inverse allard_bundle_similarity_homeomorphism).
Qed.

(** Source for [allard_blowup_similarity]: Allard 3.2(2), p. 430, and
    3.4: (μ_c ∘ τ_{-a})_# W = c^k f_♮# W for a varifold W in R^n, where
    f_♮(x, S) = (c (x − a), S); both are Radon measures with the same
    integrals of the functions in K(G_k(R^n)). Supporting lemma. *)
Lemma allard_blowup_similarity (W : set GB -> \bar R) :
  is_varifold W -> varifold_blowup W a c = measure_scale (c ^+ k) (measure_pushforward fs W).
Proof.
move=> is_W.
have is_B := varifold_blowup_varifold a is_W positive_c.
have measure_W := varifold_measure is_W.
have radon_W := varifold_radon is_W.
have homeomorphism := allard_bundle_similarity_homeomorphism.
have power_positive : 0 < c ^+ k := exprn_gt0 k positive_c.
have measure_push := measure_pushforward_is_measure fs measure_W.
have radon_push : is_radon_measure (measure_pushforward fs W).
  exact: (@proper_continuous_radon_pushforward R GB GB W measure_W radon_W fs
    (@metric_hausdorff R GB) (@grassmann_bundle_locally_compact R n k)
    (homeomorphism_continuous homeomorphism) (homeomorphism_with_inverse_proper homeomorphism)).
apply: (radon_value_unique (varifold_measure is_B) (varifold_radon is_B)
  (measure_scale_is_measure measure_push power_positive)
  (measure_scale_radon measure_push radon_push power_positive))=> F compact_F.
rewrite (varifold_blowup_radon_value a is_W positive_c compact_F).
have compact_Ff : compactly_supported_continuous_functions (F \o fs).
  exact: (@compactly_supported_compose R GB GB fs (homeomorphism_continuous homeomorphism)
    (homeomorphism_with_inverse_proper homeomorphism) F compact_F).
have integral := radon_value_integral measure_W radon_W compact_Ff.
have pushed := (@allard_injective_pushforward_integral R GB GB W fs F _ measure_W
  allard_bundle_similarity_injective).2 integral.
have scaled := measure_scale_integral measure_push power_positive pushed.
by rewrite -EFinM in scaled; rewrite (radon_valueP scaled).
Qed.

End SimilarityHomeomorphism.

Section TranslationVariation.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T a := (@varifold_translation R n a).
Local Notation DT a := (@varifold_translation_differential R n a).
Local Notation translated a V := (image_varifold (T a) (DT a) V).
Local Notation variation := (@total_first_variation R n k).

(** Source for [allard_translation_open_variation]: the translated pullback
    in the proof of Allard 4.12, p. 442: ‖δ(τ_a)_# V‖(G) ≤ ‖δV‖(τ_a^{-1}[G])
    for open G. The proof repeats the local lemma of the same name in
    AllardFirstVariationBlowup.v, which is not exported. Supporting
    lemma. *)
Lemma allard_translation_open_variation (V : set GB -> \bar R) (a : E) (G : set X) :
  is_varifold V -> open G ->
  (variation (translated a V) G <= variation V (T a @^-1` G))%E.
Proof.
move=> is_V open_G.
have class_one := @varifold_translation_class_one R n a.
have homeomorphism := @varifold_translation_homeomorphism R n a.
have continuous_T := homeomorphism_continuous homeomorphism.
have proper_T := homeomorphism_with_inverse_proper homeomorphism.
have open_preimage : @open X (T a @^-1` G).
  by move/continuousP: continuous_T; apply.
have smooth : norm_class_all_orders hN hN setT (T a).
  move=> j; apply: norm_class_add.
  - apply: (@norm_class_linear R E E N N hN hN setT (DT a 0) j).
    + by move=> x _; exact: norm_full_domain_interior.
    + exact: (norm_differential_bounded (norm_class_one_differential class_one (a:=0) I)).
  - apply: norm_class_constant=> x _.
    exact: norm_full_domain_interior.
have differential x : has_norm_differential N N setT (T a) x (DT a x).
  exact: (norm_class_one_differential class_one I).
rewrite (total_first_variation_open _ open_G).
apply: ge_ereal_sup=> _ [g [Dg [admissible ->]]].
have pullback := first_variation_pullback_admissible smooth differential
  continuous_T proper_T admissible.
pose gT x := g (T a x).
pose DgT x := Dg (T a x).
have chain : (fun x => hom_comp (Dg (T a x)) (DT a x)) = DgT.
  by apply: funext=> x; apply: hom_ext=> v.
have admissible_T : first_variation_admissible (T a @^-1` G) gT DgT.
  by rewrite chain in pullback.
have [test_g _ _] := admissible.
have [test_gT _ _] := admissible_T.
have one_positive : 0 < (1 : R) by exact: ltr01.
have action := @first_variation_affine_action R n k V (T a) (DT a) 1 1
  g gT Dg DgT is_V (varifold_translation_immersion a) one_positive one_positive
  (translation_image_bundle_map a) (translation_image_jacobian a) test_g test_gT.
have value : first_variation (translated a V) Dg = first_variation V DgT.
  rewrite action ?divr1 ?mul1r //.
  by move=> y; rewrite scale1r.
rewrite value (total_first_variation_open _ open_preimage).
apply: ereal_sup_ubound.
by exists gT, DgT.
Qed.

(** Source for [allard_blowup_open_variation]: Allard 4.12(1), p. 442,
    with the translation: ‖δ(μ_c ∘ τ_{-a})_# V‖(G) ≤ c^{k-1} ‖δV‖(f^{-1}[G])
    for open G, where f(x) = c (x − a). Supporting lemma. *)
Lemma allard_blowup_open_variation (V : set GB -> \bar R) (a : E) (c : R) (G : set X) :
  is_varifold V -> 0 < c -> open G ->
  (variation (varifold_blowup V a c) G <=
    (c ^+ k / c)%:E * variation V (allard_similarity c a @^-1` G))%E.
Proof.
move=> is_V positive_c open_G.
have is_T := allard_3_2_1_varifold is_V (varifold_translation_immersion (- a)).
have dilation_continuous :=
  homeomorphism_continuous (@varifold_homothety_homeomorphism R n c positive_c).
have open_U : @open X (@varifold_homothety R n c @^-1` G).
  by move/continuousP: dilation_continuous; apply.
rewrite /varifold_blowup (allard_4_12_1 _ is_T positive_c).
apply: lee_wpmul2l.
  by rewrite lee_fin divr_ge0 ?exprn_ge0 ?ltW.
exact: (@allard_translation_open_variation V (- a) _ is_V open_U).
Qed.

End TranslationVariation.

Section LocalSimilarity.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation HK := (@hausdorff_measure R X k).
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).
Local Notation KC U := (@compactly_supported_continuous_functions R (L U)).
Variables (c : R) (a : E).
Hypothesis positive_c : 0 < c.
Local Notation f := (allard_similarity c a).
Local Notation g := (allard_similarity_inverse c a).
Local Notation fs := (@allard_bundle_similarity R n k c a).
Variables (U U' : set X).
Hypothesis image_U : forall x, U' (f x) <-> U x.

Lemma allard_metric_subset_eq (S : set GB) (w w' : @metric_subset R GB S) :
  set_val w = set_val w' -> w = w'.
Proof.
move=> equal; apply: metric_subset_distance_separates.
by have := @mdistxx R GB (set_val w'); rewrite -[in X in mdist X _]equal.
Qed.

Lemma allard_similarity_inverse_domain (y : X) : U' y -> U (g y).
Proof. by move=> Uy; apply/image_U; rewrite allard_similarity_inverseK. Qed.

(** Source for [allard_local_similarity_map]: the restriction of
    f_♮(x, S) = (f(x), S) to a map G_k(U) → G_k(U'). Definition. *)
Definition allard_local_similarity_map (w : L U) : L U' :=
  @SigSub GB _ (pi @^-1` U') (fs (set_val w))
    (mem_set (((image_U (set_val w).1).2 (set_valP w)) : (pi @^-1` U') (fs (set_val w)))).

(** Source for [allard_local_similarity_inverse_map]: the inverse of
    [allard_local_similarity_map]. Definition. *)
Definition allard_local_similarity_inverse_map (w : L U') : L U :=
  @SigSub GB _ (pi @^-1` U) (g (set_val w).1, (set_val w).2)
    (mem_set ((allard_similarity_inverse_domain (set_valP w)) :
      (pi @^-1` U) (g (set_val w).1, (set_val w).2))).

Local Notation h := allard_local_similarity_map.
Local Notation hinv := allard_local_similarity_inverse_map.

Lemma allard_local_similarity_mapE (w : L U) : set_val (h w) = fs (set_val w).
Proof. by []. Qed.

Lemma allard_local_similarity_homeomorphism : is_homeomorphism_with_inverse h hinv.
Proof.
have positive_ci : 0 < c^-1 by rewrite invr_gt0.
have one_bound (d : R) : 0 < d -> 0 <= d + 1 by move=> d0; rewrite addr_ge0 ?ler01 ?ltW.
split.
- apply: (@metric_fixed_lipschitz_continuous R (L U) (L U') _ (c + 1) (one_bound c positive_c)).
  move=> w w'; rewrite !metric_subset_distanceE.
  exact: (@allard_bundle_similarity_distance R n k c a positive_c).
- apply: (@metric_fixed_lipschitz_continuous R (L U') (L U) _ (c^-1 + 1)
    (one_bound _ positive_ci))=> w w'; rewrite !metric_subset_distanceE.
  have := @allard_bundle_similarity_distance R n k c^-1 (- (c *: a)) positive_ci
    (set_val w) (set_val w').
  by rewrite /allard_bundle_similarity !allard_similarity_inverseE.
- move=> w; apply: allard_metric_subset_eq.
  change ((g (f (set_val w).1), (set_val w).2) = set_val w).
  by rewrite allard_similarityK; case: (set_val w).
- move=> w; apply: allard_metric_subset_eq.
  change ((f (g (set_val w).1), (set_val w).2) = set_val w).
  by rewrite allard_similarity_inverseK; case: (set_val w).
Qed.

Lemma allard_local_similarity_preimage (A : set (L U')) :
  set_val @` (h @^-1` A) = fs @^-1` (set_val @` A).
Proof.
apply/seteqP; split=> z.
- by move=> [w Aw <-]; exists (h w).
- move=> [w' Aw' w'z].
  have Uz : (pi @^-1` U) z.
    have Uw' : (pi @^-1` U') (set_val w') := set_valP w'.
    by rewrite w'z in Uw'; apply/image_U; exact: Uw'.
  have equal : h (SigSub (mem_set Uz)) = w'.
    by apply: allard_metric_subset_eq; rewrite allard_local_similarity_mapE w'z.
  exists (SigSub (mem_set Uz))=> //.
  by change (A (h (SigSub (mem_set Uz)))); rewrite equal.
Qed.

(** Source for [allard_local_similarity]: the image c^k f_♮# V of a
    varifold V in U under the similarity f, a varifold in U' = f[U]
    (Allard 3.2(2), p. 430). Definition. *)
Definition allard_local_similarity (V : set (L U) -> \bar R) : set (L U') -> \bar R :=
  measure_scale (c ^+ k) (measure_pushforward h V).

Local Notation image V := (allard_local_similarity V).

Hypotheses (open_U : open U) (open_U' : open U').

Lemma allard_local_similarity_varifold (V : set (L U) -> \bar R) :
  @allard_local_varifold R n k U V -> @allard_local_varifold R n k U' (image V).
Proof.
move=> [measure_V radon_V].
have homeomorphism := allard_local_similarity_homeomorphism.
have power_positive : 0 < c ^+ k := exprn_gt0 k positive_c.
have measure_push := measure_pushforward_is_measure h measure_V.
split; first exact: measure_scale_is_measure measure_push power_positive.
apply: (measure_scale_radon measure_push _ power_positive).
apply: (@proper_continuous_radon_pushforward R (L U) (L U') V measure_V radon_V h).
- exact: (@metric_hausdorff R (L U')).
- exact: (@allard_local_bundle_locally_compact R n k U' open_U').
- exact: (homeomorphism_continuous homeomorphism).
- exact: (homeomorphism_with_inverse_proper homeomorphism).
Qed.

(** Source for [allard_local_similarity_weight]: ‖c^k f_♮# V‖(A) =
    c^k ‖V‖(f^{-1}[A]), Allard 3.2(2), p. 430. Supporting lemma. *)
Lemma allard_local_similarity_weight (V : set (L U) -> \bar R) (A : set X) :
  @local_varifold_weight R n k U' (image V) A =
    ((c ^+ k)%:E * @local_varifold_weight R n k U V (f @^-1` A))%E.
Proof. by []. Qed.

(** Source for [allard_local_similarity_radon_value]: ∫ F d(c^k f_♮# V) =
    c^k ∫ F ∘ f_♮ dV for F ∈ K(G_k(U')), Allard 3.2(2), p. 430.
    Supporting lemma. *)
Lemma allard_local_similarity_radon_value (V : set (L U) -> \bar R) (F : L U' -> R) :
  @allard_local_varifold R n k U V -> KC U' F ->
  radon_value (image V) F = c ^+ k * radon_value V (F \o h).
Proof.
move=> [measure_V radon_V] compact_F.
have homeomorphism := allard_local_similarity_homeomorphism.
have power_positive : 0 < c ^+ k := exprn_gt0 k positive_c.
have measure_push := measure_pushforward_is_measure h measure_V.
have compact_Fh : KC U (F \o h).
  exact: (@compactly_supported_compose R (L U) (L U') h
    (homeomorphism_continuous homeomorphism) (homeomorphism_with_inverse_proper homeomorphism)
    F compact_F).
have integral := radon_value_integral measure_V radon_V compact_Fh.
have pushed := (@allard_injective_pushforward_integral R (L U) (L U') V h F _ measure_V
  (can_inj (homeomorphism_left_inverse homeomorphism))).2 integral.
have scaled := measure_scale_integral measure_push power_positive pushed.
by rewrite -EFinM in scaled; rewrite (radon_valueP scaled).
Qed.

(** Source for [allard_local_similarity_integral]: the image of an
    integral varifold V = Σ_i c_i v(E_i) is Σ_i c_i v(f[E_i]), Allard
    3.5, p. 431, with 3.2(2). Supporting lemma. *)
Theorem allard_local_similarity_integral (V : set (L U) -> \bar R) :
  @is_local_integral_varifold R n k U V -> @is_local_integral_varifold R n k U' (image V).
Proof.
move=> [is_V [ci [Ei [ci_positive Ei_U Ei_measurable Ei_rectifiable V_sum]]]].
split; first exact: allard_local_similarity_varifold.
exists ci, (fun i => f @` Ei i); split.
- exact: ci_positive.
- by move=> i _ [x Ex <-]; exact: (image_U x).2 (Ei_U i x Ex).
- by move=> i; exact: allard_similarity_measurable.
- move=> i K compact_K K_U'.
  have image_K : @compact X (g @` K).
    apply: continuous_compact=> //.
    exact: continuous_subspaceT (@allard_similarity_inverse_continuous R n c a positive_c).
  have K_U : g @` K `<=` U.
    by move=> _ [y Ky <-]; exact: allard_similarity_inverse_domain (K_U' y Ky).
  have equal : f @` Ei i `&` K = f @` (Ei i `&` g @` K).
    apply/seteqP; split=> y.
    + move=> [[x Ex <-] Kfx]; exists x=> //; split=> //.
      by exists (f x)=> //; rewrite allard_similarityK.
    + move=> [x [Ex [y' Ky' xy]] <-]; rewrite -xy in Ex *; split.
      * by exists (g y').
      * by rewrite allard_similarity_inverseK.
  rewrite equal; apply: allard_similarity_rectifiable=> //.
  exact: Ei_rectifiable image_K K_U.
- move=> A; rewrite /allard_local_similarity /measure_scale /measure_pushforward V_sum.
  rewrite -nonnegative_sum_scale ?exprn_ge0 ?ltW //; last first.
    move=> i _; apply: mule_ge0; first by rewrite lee_fin ler0n.
    exact: (measure_nonnegative (@hausdorff_measure_is_measure R X k)).
  congr nonnegative_sum; apply: funext=> i.
  rewrite allard_local_similarity_preimage
    (@allard_similarity_set_varifold R n k c a positive_c).
  by rewrite muleCA.
Qed.

Local Notation cut V C := (@allard_local_base_cut R n k U V C).
Local Notation cut' W C := (@allard_local_base_cut R n k U' W C).

(** Source for [allard_local_similarity_cut]: the part of c^k f_♮# V over
    a compact C ⊆ U' is (μ_c ∘ τ_{-a})_# of the part of V over f^{-1}[C],
    Allard 3.2(2), p. 430, and 4.2. Supporting lemma. *)
Lemma allard_local_similarity_cut (V : set (L U) -> \bar R) (C : set X) :
  @allard_local_varifold R n k U V -> compact C -> C `<=` U' ->
  cut' (image V) C = varifold_blowup (cut V (f @^-1` C)) a c.
Proof.
move=> is_V compact_C C_U'.
have compact_fC : @compact X (f @^-1` C).
  have image_C : @compact X (g @` C).
    apply: continuous_compact=> //.
    exact: continuous_subspaceT (@allard_similarity_inverse_continuous R n c a positive_c).
  by rewrite -(@allard_similarity_inverse_image R n c a positive_c).
have fC_U : f @^-1` C `<=` U by move=> x Cfx; apply/image_U; exact: C_U'.
have is_cut := allard_local_base_cut_varifold is_V compact_fC fC_U.
by rewrite (@allard_blowup_similarity R n k c a positive_c _ is_cut).
Qed.

(** Source for [allard_local_similarity_variation]: ‖δ(c^k f_♮# V)‖(G) ≤
    c^{k-1} ‖δV‖(f^{-1}[G]) for open G ⊆ R^n, Allard 4.12(1), p. 442,
    for varifolds in open sets (4.2). Supporting lemma. *)
Theorem allard_local_similarity_variation (V : set (L U) -> \bar R) (G : set X) :
  @allard_local_varifold R n k U V -> open G ->
  (@allard_local_total_first_variation R n k U' (image V) G <=
    (c ^+ k / c)%:E * @allard_local_total_first_variation R n k U V (f @^-1` G))%E.
Proof.
move=> is_V open_G.
have is_image := allard_local_similarity_varifold is_V.
have continuous_f := @allard_similarity_continuous R n c a positive_c.
have measure_V := allard_local_total_first_variation_is_measure is_V.
apply: (extended_real_supremum_least (measure_family_supremum_specification _ _ _)).
move=> _ [D [[compact_D D_U'] ->]].
have compact_fD : @compact X (f @^-1` D).
  have image_D : @compact X (g @` D).
    apply: continuous_compact=> //.
    exact: continuous_subspaceT (@allard_similarity_inverse_continuous R n c a positive_c).
  by rewrite -(@allard_similarity_inverse_image R n c a positive_c).
have fD_U : f @^-1` D `<=` U by move=> x Dfx; apply/image_U; exact: D_U'.
have is_cut := allard_local_base_cut_varifold is_V compact_fD fD_U.
have open_DG : open (interior D `&` G) := openI (open_interior D) open_G.
have open_pre : @open X (f @^-1` (interior D `&` G)).
  by move/continuousP: continuous_f; apply.
have pre_interior : f @^-1` (interior D `&` G) `<=` @interior X (f @^-1` D).
  rewrite -(@open_subsetE X _ (f @^-1` D) open_pre)=> x [Dfx _].
  exact: (@interior_subset X D (f x) Dfx).
rewrite /measure_restrict (allard_local_similarity_cut is_V compact_D D_U').
apply: le_trans (@allard_blowup_open_variation R n k _ a c _ is_cut positive_c open_DG) _.
apply: lee_wpmul2l; first by rewrite lee_fin divr_ge0 ?exprn_ge0 ?ltW.
rewrite -(allard_local_total_first_variationE is_V compact_fD fD_U pre_interior).
apply: (measure_mono measure_V)=> x [].
by [].
Qed.

End LocalSimilarity.
