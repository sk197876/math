(** MK2, proof of Lemma 8.2(t), p. 38: the area-formula step
      "The points of A(x) of positive density have density at least 1,
       and the Jacobian of p on each approximate tangent plane is at most
       1. The area formula and |Dg|^2 ≤ m ‖Dg‖^2 therefore give
       ‖Dg‖^2_{L^2(X ∩ B(0, s))}
         ≤ m Q (1 + L^2) ∫_{A ∩ p^{-1}[X ∩ B(0, s)] × G(n, m)} ‖S − T‖^2 dV(z, S)."
    This file proves the property [mk2_area_tilt_inequality] of
    Section8GradientArea.v for every orthogonal projection p of R^n onto
    R^m and every m-plane T ([mk2_area_tilt_inequality_of_projection],
    [mk2_area_tilt_inequality_of]), and hence 8.2(t) from Menne (2012) 5.7
    alone ([mk2_8_2_t_of]).

    Proof. Let V be an integral varifold in the open set U and K ⊆ U
    compact. Choose an open set H and a compact set K' with
    K ⊆ H ⊆ K' ⊆ U ([allard_radial_smooth_localisation]).
    The part V' of V over K' is an integral varifold in R^n with weight
    ‖V‖⌞K' (Allard 3.5, [allard_local_integral_cut]); at the points of H
    the densities and the approximate tangent planes of ‖V'‖ and ‖V‖
    agree (Federer 2.10.19(4), 3.2.16). By Allard 3.5(1)(b) there is a
    Borel map t with t(z) = Tan^m(‖V'‖, z) for ‖V'‖ almost all z and
    V' = (z ↦ (z, t(z)))_# ‖V'‖. Hence the function
    ψ(z) = ‖t(z) − T‖^2 satisfies ∫_K ψ d‖V'‖ = ∫_{K × G(n, m)} ‖S − T‖^2 dV.
    Expand ψ on K as Σ_j r_j 1_{A_j} (Federer 2.3.3) and replace each
    A_j ∩ K by a Borel set B_j ⊆ K of the same ‖V'‖ measure (Federer
    2.2.3). Codex's coarea formula [menne_defect_integral_ambient_coarea]
    gives ∫ Σ_{z ∈ B_j ∩ p^{-1}{y}} Θ^m(‖V'‖, z) dL^m y = ν(B_j) ≤ ‖V'‖(B_j),
    where ν(B) = ∫_{B × G(n, m)} J_m(p|S) dV'(z, S) and J_m(p|S) ≤ 1.
    For L^m almost all y ∈ D the hypothesis supplies z ∈ K with p(z) = y,
    Θ^m(‖V‖, z) a positive integer and F(y) ≤ c ‖Tan^m(‖V‖, z) − T‖^2;
    outside the image under p of the set N of points of K of positive
    density with t(z) ≠ Tan^m(‖V'‖, z), whose L^m measure is at most
    H^m(N) ≤ ‖V'‖(N) = 0, this gives
    F(y) ≤ c ψ(z) ≤ c Σ_j r_j Σ_{z ∈ B_j ∩ p^{-1}{y}} Θ^m(‖V'‖, z).
    Integration (Federer 2.4.8) yields the assertion.

    Divergences. MK2 invokes the area formula for p on the rectifiable
    carrier of V. The proof here uses the coarea formula of Codex's
    [menne_defect_integral_ambient_coarea], which is the area formula for
    the m-dimensional carrier, for Borel sets, and passes to the weight ψ
    by the expansion of Federer 2.3.3 and 2.4.8, as in Federer 3.2.12. The
    integral over A ∩ p^{-1}[X ∩ B(0, s)] is replaced by the integral over
    a compact set K, as recorded in Section8GradientArea.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness NormMetric Hom AdjointUP MetricSubsetBackground MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction MeasurePushforward MeasureDensity
  MeasureDensityUP PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  PartialFunctionPrecomposition RealMetricBackground ExtendedRealOrderTopology MetricClosedBalls
  MetricDensities MetricDensityZero EuclideanLebesgueDimensions EuclideanHausdorffLebesgue
  EuclideanLebesgueCompactInner EuclideanHomOperator SummableRealFunctionUP RadonMeasureUP
  RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel BorelFamilyBasic BorelFunctionUP
  BorelFunctionBasic BVCurveMeasurable MeasurableFunctionUP MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureNonnegativeIntegral
  ContinuousRadonDensity RestrictedUpperIntegral RestrictedFunctionMeasurability
  MeasureSubsetIntegral MeasureUpperIntegralMonotone MeasureIntegralGraphEquivalence
  MeasureTotalPositiveScale TotalNonnegativeSeriesIntegral WeightedCharacteristicExpansionUP
  WeightedCharacteristicExpansion WeightedCharacteristicIntegral PositiveVanishingWeightsSealed
  CharacteristicFunctionUP NonnegativeSum NonnegativeSumSupport MappingMultiplicity
  HausdorffMeasure HausdorffClosedCoverAgreement HausdorffLipschitzImages LipschitzUP
  NormMetricScaleContinuity PushforwardIntegral MeasureDensityNullSets MeasurableRealEmbedding
  MeasureApproximateTangentUP RestrictedApproximateTangent RectifiableSetUP RectifiableElementary
  EuclideanBoundedRectifiability CoveringFamilyUP CompactSetDistanceProfile CompactMetricBounded
  MetricBoundedClosureLaws EuclideanProjectionMetric EuclideanProjectionSpace
  OrthogonalInjectionSpaces EuclideanOrthogonalInvariantMeasures NonnegativeDensitySetUpperBound
  RealFiniteDensityIntegral MeasurableGraphEquivalence.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardRectifiableVarifolds AllardRectifiableSeries AllardRectifiableStructure AllardSetVarifold
  AllardLocalIntegralCut AllardLocalWeightRegularity AllardCompactnessStatement
  AllardRadialSmoothLocalisation.
From Menne2012 Require Import NaturalFibreMultiplicity FibreDensityMeasurability
  DefectProjectionJacobian DefectAmbientCoarea.
From Allard Require Import AllardLocalFirstVariation.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements
  ApproximationStatement.
From Menne2012 Require Import MultiplePointAverage ProjectionPairGeometry Lemma57Statement.
From MK2 Require Import Section8TiltMeasures Section8LemmaSetting Section8HoleEstimate
  Section8GradientBound Section8GradientArea Section8GradientL2.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientAreaFormula.
Variables (R : realType) (m k : nat).
Local Notation E := (R_n R (m + k)).
Local Notation Em := (R_n R m).
Local Notation P := (@euclidean_inner_productP R (m + k)).
Local Notation X := (inner_metric_space P).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm P)).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation G := (projection_grassmann R (m + k) m).
Local Notation GB := (grassmann_bundle R (m + k) m).
Local Notation pi := (@grassmann_bundle_point R (m + k) m).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation HY := (@hausdorff_measure R Xm m).
Local Notation ON := (@euclidean_operator_norm R (m + k) (m + k)).
Local Notation tau := (@approximate_tangent_plane R (m + k) m).

Variables (T : G) (p : Hom E Em).
Hypothesis p_orth : euclidean_orthogonal_projections R (m + k) m p.
Local Notation pm := (fun z : X => (p z : Xm)).
Let p' : orthogonal_projection_metric_space R (m + k) m := exist _ p (mem_set p_orth).
Local Notation Lp := (hom_of_linear (euclidean_projection_linear p')).
Local Notation w := (mk2_squared_tilt_weight T).

Variables (U : set X) (V : set (Loc U) -> \bar R) (K Kc H : set X).
Hypotheses (open_U : open U) (integral_V : is_local_integral_varifold V)
  (compact_K : compact K) (compact_Kc : compact Kc) (Kc_U : Kc `<=` U)
  (open_H : open H) (K_H : K `<=` H) (H_Kc : H `<=` Kc).
Local Notation mu := (local_varifold_weight V).
Local Notation Vc := (allard_local_base_cut V Kc).
Local Notation muc := (varifold_weight Vc).
Local Notation dens := (@menne_natural_density_value R XN muc m).
Local Notation nu := (menne_defect_jacobian_measure Lp Vc).
Local Notation W := (pm @` K).

Local Lemma is_V : allard_local_varifold V.
Proof. exact: integral_V.1. Qed.

Local Lemma varifold_Vc : is_varifold Vc.
Proof. exact: (allard_local_base_cut_varifold is_V compact_Kc Kc_U). Qed.

Local Lemma integral_Vc : is_integral_varifold Vc.
Proof. exact: (allard_local_integral_cut open_U compact_Kc Kc_U integral_V). Qed.

Local Lemma muc_agree S : S `<=` Kc -> muc S = mu S.
Proof.
move=> sub_S; rewrite allard_local_base_cut_weight; congr mu.
by apply/seteqP; split=> x; [case | move=> hx; split=> //; exact: sub_S].
Qed.

Local Lemma muc_finite : (muc setT < +oo)%E.
Proof.
have [_ radon_c] := allard_3_1 varifold_Vc.
have -> : muc setT = muc Kc by rewrite !allard_local_base_cut_weight setTI setIid.
exact: (radon_compact_finite radon_c compact_Kc).
Qed.

Local Lemma near_H z : H z -> exists2 d : R, 0 < d & forall y, mdist z y < d -> Kc y.
Proof.
move=> Hz.
have nbhs_H : nbhs z H by apply: open_nbhs_nbhs; split.
have /nbhs_ballP [d d0 ball_sub] := nbhs_H.
by exists d=> // y zy; apply: H_Kc; exact: ball_sub.
Qed.

(** Source for [mk2_cut_densities_agree]: Federer 2.10.19, p. 181: the
    m-dimensional densities of ‖V'‖ = ‖V‖⌞K' and ‖V‖ agree at the points
    of the open set H ⊆ K'. Supporting lemma. *)
Lemma mk2_cut_densities_agree z : H z ->
  upper_metric_density m muc z = upper_metric_density m mu z /\
  lower_metric_density m muc z = lower_metric_density m mu z.
Proof.
move=> Hz; have [d d0 near] := near_H Hz.
apply: (metric_densities_local_congr m d0)=> s /andP [_ sd].
apply: muc_agree=> y hy; apply: near.
exact: le_lt_trans hy sd.
Qed.

(** Source for [mk2_cut_tangent_agree]: Federer 3.2.16, p. 252, and
    2.10.19(4), p. 181: Tan^m(‖V‖⌞K', z) = Tan^m(‖V‖, z) for z in the open
    set H ⊆ K', since ‖V‖⌞(R^n ∖ K') has density zero at z. Supporting
    lemma. *)
Lemma mk2_cut_tangent_agree z (S : G) : H z ->
  (partial_function_graph (tau muc) z S <-> partial_function_graph (tau mu) z S).
Proof.
move=> Hz; have [d d0 near] := near_H Hz.
have measure_mu := allard_local_weight_is_measure is_V.
have muc_restrict : muc = measure_restrict mu Kc.
  by apply: funext=> A; rewrite allard_local_base_cut_weight /measure_restrict setIC.
have mu_restrict : mu = measure_restrict mu setT.
  by apply: funext=> A; rewrite /measure_restrict setTI.
have measure_far := measure_restrict_is_measure measure_mu (setT `\` Kc).
have far : partial_function_graph
    (metric_density m (measure_restrict mu (setT `\` Kc))) z 0%E.
  apply/(metric_density_zero_iff_upper_zero m z measure_far).
  apply/(metric_upper_density_zero_iff_small m z measure_far)=> e e0.
  exists d; split=> // s /andP [s0 sd].
  rewrite /metric_ball_density /measure_restrict.
  have -> : (setT `\` Kc) `&` metric_closed_ball z s = set0.
    apply/seteqP; split=> y // [[_ outside] ball_y].
    by apply: outside; apply: near; exact: le_lt_trans ball_y sd.
  by rewrite (measure_empty measure_mu) mul0e lee_fin ltW.
have equal := @restricted_approximate_tangent_equal R _ _ (inner_norm_real_norm P) m mu
  Kc setT z measure_mu (@subsetT _ Kc) far.
by rewrite !approximate_tangent_planeE muc_restrict equal -mu_restrict.
Qed.

(** Source for [mk2_cut_squared_tilt]: Allard 3.5, p. 431: the squared
    tilt measure of V' = V⌞K' and of V agree on K ⊆ K'. Supporting
    lemma. *)
Lemma mk2_cut_squared_tilt :
  mk2_squared_tilt T Vc K = mk2_squared_tilt T (@allard_local_to_ambient R (m + k) m U V) K.
Proof.
rewrite /mk2_squared_tilt /measure_pushforward.
apply: (allard_local_base_cut_density_agreement _ is_V compact_Kc Kc_U).
by move=> z hz; apply: H_Kc; exact: K_H.
Qed.

(** Source for [mk2_cut_jacobian_upper]: Menne (2012), proof of 5.7(7),
    p. 31: ν(B) = ∫_{B × G(n, m)} J_m(p|S) dV'(z, S) ≤ ‖V'‖(B), since
    0 ≤ J_m(p|S) ≤ 1 (Federer 2.4.10). Supporting lemma. *)
Lemma mk2_cut_jacobian_upper (B : set X) : (nu B <= muc B)%E.
Proof.
have [measure_c radon_c] := varifold_Vc.
have regular_c := radon_borel_regular measure_c radon_c.
have projection_L : is_orthogonal_projection (@euclidean_inner_product R (m + k))
    (@euclidean_inner_product R m) (hom_as_linear Lp) := orthogonal_projection_map_projection p'.
pose rho := measure_with_density Vc (real_total_integrand (menne_defect_bundle_jacobian Lp)).
change (is_true ((rho (pi @^-1` B) <= Vc (pi @^-1` B))%E)).
have bound := @nonnegative_density_set_upper_bound R GB Vc rho measure_c
  (fun z => (menne_defect_bundle_jacobian Lp z)%:E) (pi @^-1` B) 1
  (borel_regular_is_regular measure_c regular_c)
  (real_finite_density_total_laws (measure_with_density_laws Vc _)) ltr01.
rewrite mul1e in bound; apply: bound=> z _; rewrite lee_fin.
exact: (andP (@menne_defect_bundle_jacobian_bounds R m (m + k) Lp projection_L z)).2.
Qed.

Local Lemma pm_lipschitz : is_metric_lipschitz_bound setT pm 1.
Proof.
split=> // x y _ _; rewrite mul1r.
exact: (@euclidean_projection_nonexpanding R (m + k) m p' x y).
Qed.

Local Lemma compact_W : compact W.
Proof.
have continuous_p : continuous pm.
  apply: (@metric_fixed_lipschitz_continuous R X Xm _ 1 ler01)=> x y.
  by rewrite mul1r; exact: (@euclidean_projection_nonexpanding R (m + k) m p' x y).
exact: (continuous_compact (continuous_subspaceT continuous_p) compact_K).
Qed.

(** Source for [mk2_cut_fibre_integral]: Menne (2012), proof of 5.7(7),
    p. 31, with the coarea formula of Codex's
    [menne_defect_integral_ambient_coarea]: for a Borel set B ⊆ K,
    ∫_{p[K]} Σ_{z ∈ B ∩ p^{-1}{y}} Θ^m(‖V'‖, z) dH^m y = ν(B). Supporting
    lemma. *)
Lemma mk2_cut_fibre_integral (B : set X) : borel_set B -> B `<=` K ->
  is_measure_integral HY (partial_function_total (fun y : Xm =>
    if pselect (W y) then @menne_natural_fibre_sum R X Xm pm B dens y else 0%E)) (nu B).
Proof.
move=> borel_B B_K.
have measure_L := euclidean_lebesgue_is_measure R m.
have measure_H := @hausdorff_measure_is_measure R Xm m.
have eq_HL : HY = Leb by apply: funext=> A; exact: (euclidean_hausdorff_spherical_lebesgue A).1.
have W_finite := @radon_compact_finite R Xm Leb (euclidean_lebesgue_radon R m) W compact_W.
have measurable_W : measure_measurable HY W.
  exact: (borel_regular_borel_measurable measure_H (@hausdorff_measure_borel_regular R Xm m)
    (closed_borel_set (compact_closed (@metric_hausdorff R Xm) compact_W))).
have rectifiable_W : is_measure_m_rectifiable HY m W.
  have W_bounded : metric_set_bounded W.
    case: (pselect (W !=set0))=> nonempty_W.
    - pose C := (exist _ W (mem_set (conj compact_W nonempty_W)) : compact_metric_set Xm).
      exact: compact_metric_diameter_finite C.
    - have -> : W = set0 by apply/seteqP; split=> y hy; exfalso; apply: nonempty_W; exists y.
      exact: metric_bounded_empty.
  split; last by rewrite eq_HL.
  split; first exact: hausdorff_measure_is_measure.
  exists W; split; last first.
    by rewrite /measure_almost_included setDv measure_empty //; exact: hausdorff_measure_is_measure.
  exact: rectifiable_countably_rectifiable (euclidean_bounded_identity_rectifiable W_bounded).
have coarea := @menne_defect_integral_ambient_coarea R m (m + k) p' Vc (leq_addr k m) integral_Vc
  B K W borel_B B_K compact_K rectifiable_W measurable_W
  (fun x hx => ex_intro2 _ _ x (B_K x hx) erefl).
apply: (measure_integral_graph_equivalent _ coarea)=> y a.
case: (pselect (W y))=> hy.
- rewrite (partial_function_zero_extension_on _ _ _ hy).
  change (@menne_natural_fibre_sum R X Xm pm B dens y = a <->
    (if pselect (W y) then @menne_natural_fibre_sum R X Xm pm B dens y else 0%E) = a).
  by case: pselect.
- rewrite (partial_function_zero_extension_off _ _ _ hy).
  change (a = 0%E <-> (if pselect (W y) then @menne_natural_fibre_sum R X Xm pm B dens y
    else 0%E) = a).
  by case: pselect=> // _; split=> ->.
Qed.

Variable t : X -> G.
Hypotheses (borel_t : is_borel_function t)
  (tangent_t : measure_almost_equal muc (tau muc) (partial_function_total t))
  (image_t : Vc = measure_pushforward (fun x : X => ((x, t x) : GB)) muc).
Local Notation graph := (fun x : X => ((x, t x) : GB)).
Local Notation psi := (fun x : X => ((w (graph x))%:E : extended_real_line R)).
Local Notation N := (K `&` [set z | (0 < upper_metric_density m muc z)%E] `&`
  ~` partial_function_agreement (tau muc) (partial_function_total t)).

(** Source for [mk2_cut_null_projection]: Menne (2012), proof of 5.7(7),
    p. 32, and Federer 2.10.11, 2.10.19(3): L^m(p[N]) ≤ H^m(N) ≤ ‖V'‖(N) = 0
    for the set N of points z ∈ K with Θ^{*m}(‖V'‖, z) > 0 and
    t(z) ≠ Tan^m(‖V'‖, z). Supporting lemma. *)
Lemma mk2_cut_null_projection : Leb (pm @` N) = 0%E.
Proof.
have [measure_c _] := allard_3_1 varifold_Vc.
have positive z : N z -> (0 < upper_metric_density m muc z)%E by case=> [[]].
have HN := allard_integral_hausdorff_weight_bound integral_Vc muc_finite positive.
have null : muc N = 0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative measure_c) andbT -tangent_t.
  by apply: (measure_mono measure_c)=> z [].
have image := @hausdorff_lipschitz_image_bound R X Xm pm 1 m pm_lipschitz N.
rewrite expr1n mul1e in image.
rewrite -(euclidean_hausdorff_spherical_lebesgue _).1.
apply/eqP; rewrite eq_le (measure_nonnegative (@hausdorff_measure_is_measure R Xm m)) andbT.
by apply: le_trans (le_trans image HN) _; rewrite null.
Qed.

Local Lemma psi_measurable (nu' : set X -> \bar R) :
  is_measure nu' -> is_borel_regular_measure nu' ->
  is_measure_measurable_function nu' (partial_function_total psi).
Proof.
move=> measure_nu regular_nu.
have continuous_w : continuous (w : GB -> real_line_metric R).
  exact: (@mk2_squared_tilt_weight_continuous R (m + k) m T).
apply: (borel_map_measure_measurable measure_nu regular_nu).
have borel_w : is_borel_function (fun z : GB => ((w z)%:E : extended_real_line R)).
  exact: (borel_function_composition (continuous_borel_function continuous_w)
    (continuous_borel_function (@real_extended_embedding_continuous R))).
exact: (borel_function_composition (@graph_map_borel R (m + k) m t borel_t) borel_w).
Qed.

(** Source for [mk2_cut_psi_integral]: Allard 3.5(1)(b), p. 432, and
    Federer 2.4.18, p. 90: ∫_K ‖t(z) − T‖^2 d‖V'‖ z
    = ∫_{K × G(n, m)} ‖S − T‖^2 dV'(z, S). Supporting lemma. *)
Lemma mk2_cut_psi_integral :
  is_measure_integral (measure_restrict muc K) (partial_function_total psi)
    (mk2_squared_tilt T Vc K).
Proof.
have [measure_c radon_c] := allard_3_1 varifold_Vc.
have regular_c := radon_borel_regular measure_c radon_c.
have measure_cK := measure_restrict_is_measure measure_c K.
have [measure_V radon_V] := varifold_Vc.
pose A := pi @^-1` K.
have compact_A : compact A by exact: grassmann_bundle_point_proper compact_K.
have measure_nu := measure_restrict_is_measure measure_V A.
have measurable_A : measure_measurable Vc A.
  exact: (radon_compact_measurable measure_V radon_V compact_A).
have continuous_w := @mk2_squared_tilt_weight_continuous R (m + k) m T.
have nonnegative_w z : 0 <= w z by exact: sqr_ge0.
have measurable_w := @continuous_radon_density_measurable R GB Vc measure_V radon_V w
  continuous_w.
have measurable_restricted := measurable_function_for_restricted_measure measure_V A measurable_w.
have nonnegative_restricted := @continuous_radon_density_nonnegative R GB
  (measure_restrict Vc A) measure_nu w nonnegative_w.
have [integral _] := nonnegative_measurable_function_integral measure_nu
  measurable_restricted nonnegative_restricted.
have value := measure_upper_integral_unique (measure_upper_integral_specification _ _)
  integral.2.1.
rewrite (restricted_upper_integral_zero_extension measure_V (real_total_integrand w) measurable_A)
  -/(measure_subset_upper_integral Vc A (real_total_integrand w))
  -(measure_with_density_laws Vc (real_total_integrand w) A) in value.
rewrite -value in integral.
have push : measure_restrict Vc A = measure_pushforward graph (measure_restrict muc K).
  apply: funext=> S.
  transitivity (measure_pushforward graph muc (A `&` S)).
    by rewrite /measure_restrict -image_t.
  by rewrite /measure_pushforward /measure_restrict /=; congr muc.
rewrite push in integral.
have measurable_psi := measurable_function_for_restricted_measure measure_c K
  (psi_measurable measure_c regular_c).
have graph_psi x a : partial_function_graph (partial_function_total psi) x a <->
    partial_function_graph (partial_function_precompose graph (real_total_integrand w)) x a.
  exact: (iff_sym (real_total_integrand_graph w (graph x) a)).
have measurable_pre := measurable_function_graph_equivalent graph_psi measurable_psi.
have pulled := (@measure_pushforward_integral_iff R X GB (measure_restrict muc K) measure_cK graph
  (real_total_integrand w) measurable_pre (mk2_squared_tilt T Vc K)).2 integral.
exact: (measure_integral_graph_equivalent (fun x a => iff_sym (graph_psi x a)) pulled).
Qed.

(** Source for [mk2_cut_area_bound]: MK2, proof of Lemma 8.2(t), p. 38,
    the area-formula step (header), for the part V' of V over K': if for
    L^m almost all y ∈ D there are z ∈ K with p(z) = y, Θ^m(‖V‖, z) a
    positive integer and F(y) ≤ c ‖Tan^m(‖V‖, z) − T‖^2, then
    ∫^*_D F dL^m ≤ c ∫_{K × G(n, m)} ‖S − T‖^2 dV'(z, S). Proof step. *)
Lemma mk2_cut_area_bound (D : set Xm) (F : Em -> R) (c : R) :
  0 <= c -> (forall y, 0 <= F y) ->
  measure_almost_everywhere_on Leb D [set y | exists (z : X) (S : G),
    [/\ K z, p z = y,
      exists2 j : nat, (0 < j)%N &
        partial_function_graph (metric_density m mu) z (j%:R)%:E,
      partial_function_graph (tau mu) z S &
      F y <= c * ON ((set_val S : Hom E E) - set_val T) ^+ 2]] ->
  (measure_with_density Leb (real_total_integrand F) D <= c%:E * mk2_squared_tilt T Vc K)%E.
Proof.
move=> c_ge0 F_ge0 good.
have [measure_c radon_c] := allard_3_1 varifold_Vc.
have regular_c := radon_borel_regular measure_c radon_c.
pose muK := measure_restrict muc K.
have measure_muK : is_measure muK := measure_restrict_is_measure measure_c K.
have measure_H := @hausdorff_measure_is_measure R Xm m.
have eq_HL : HY = Leb.
  by apply: funext=> A; exact: (euclidean_hausdorff_spherical_lebesgue A).1.
pose r := @PositiveVanishingWeights.value R.
have weights := @PositiveVanishingWeights.laws R.
have r_pos := expansion_weights_positive weights.
have psi_ge0 x : (0 <= psi x)%E by rewrite lee_fin; exact: sqr_ge0.
have [A [g [expansion _]]] := @measurable_weighted_characteristic_expansion R X muK measure_muK
  psi r (measurable_function_for_restricted_measure measure_c K
    (psi_measurable measure_c regular_c)) psi_ge0 weights.
have closed_K : closed K := compact_closed (@metric_hausdorff R X) compact_K.
have cover j : exists Bj : set X,
    [/\ borel_set Bj, Bj `<=` K, A j `&` K `<=` Bj & muc Bj = muK (A j)].
  have [B [sub [borel_B eq_B]]] := borel_regular_cover regular_c (A j `&` K).
  exists (B `&` K); split.
  - exact: (borel_family_binary_intersection (borel_sets_family X) borel_B
      (closed_borel_set closed_K)).
  - by move=> x [].
  - by move=> x hx; split; [exact: sub | exact: hx.2].
  - rewrite /muK /measure_restrict (setIC K (A j)); apply/eqP; rewrite eq_le; apply/andP; split.
      by rewrite eq_B; apply: (measure_mono measure_c)=> x [].
    by apply: (measure_mono measure_c)=> x hx; split; [exact: sub | exact: hx.2].
have [Bf hBf] := choice cover.
pose u j y := if pselect (W y) then @menne_natural_fibre_sum R X Xm pm (Bf j) dens y else 0%E.
have u_ge0 j y : (0 <= u j y)%E.
  rewrite /u /=; case: (pselect (W y))=> [hW | hW] //.
  exact: nonnegative_sum_nonnegative.
have integral_u j : is_measure_integral HY (partial_function_total (u j)) (nu (Bf j)).
  by have [borel_j sub_j _ _] := hBf j; exact: mk2_cut_fibre_integral borel_j sub_j.
pose Phi y := nonnegative_sum setT (fun j => ((r j)%:E * u j y)%E).
pose a := nonnegative_sum setT (fun j => ((r j)%:E * nu (Bf j))%E).
have integral_Phi : is_measure_integral HY (partial_function_total Phi) a.
  apply: (total_nonnegative_series_integral measure_H).
    by move=> j y; apply: mule_ge0=> //; rewrite lee_fin ltW.
  by move=> j; exact: (measure_total_positive_scale_integral measure_H (r_pos j) (integral_u j)).
have integral_cPhi : is_measure_integral HY
    (partial_function_total (fun y => (c%:E * Phi y)%E)) (c%:E * a)%E.
  have [c_pos | c_le0] := ltP 0 c.
    exact: (measure_total_positive_scale_integral measure_H c_pos integral_Phi).
  have c0 : c = 0 by apply/eqP; rewrite eq_le c_le0 c_ge0.
  rewrite c0 mul0e.
  apply: (measure_integral_graph_equivalent _ (measure_extended_zero_integral measure_H))=> y b.
  by change ((0 : \bar R) = b <-> (0%:E * Phi y)%E = b); rewrite mul0e.
pose Good := [set y | exists (z : X) (S : G),
  [/\ K z, p z = y,
    exists2 j : nat, (0 < j)%N &
      partial_function_graph (metric_density m mu) z (j%:R)%:E,
    partial_function_graph (tau mu) z S &
    F y <= c * ON ((set_val S : Hom E E) - set_val T) ^+ 2]].
have bound y : Good y -> ~ (pm @` N) y -> ((F y)%:E <= c%:E * Phi y)%E.
  move=> [z [S [Kz pz [j j_pos dens_j] tan_S F_bound]]] notN.
  have Hz := K_H Kz.
  have [up_eq low_eq] := mk2_cut_densities_agree Hz.
  move: dens_j=> /metric_density_graph [up_j low_j].
  have up_c : upper_metric_density m muc z = (j%:R)%:E by rewrite up_eq.
  have low_c : lower_metric_density m muc z = (j%:R)%:E by rewrite low_eq.
  have tan_c := (mk2_cut_tangent_agree S Hz).2 tan_S.
  have t_z : t z = S.
    have agree : partial_function_agreement (tau muc) (partial_function_total t) z.
      apply: contrapT=> not_agree; apply: notN; exists z=> //.
      by split=> //; split=> //; rewrite /= up_c lte_fin ltr0n.
    have [S' [tan' t']] := agree.
    by rewrite (partial_function_single_valued tan_c tan'); exact: t'.
  have dens_z : dens z = j.
    by apply: (@menne_natural_density_valueE R XN muc m z j); split.
  apply: (@le_trans _ _ (c%:E * psi z)%E).
    by rewrite /= t_z -EFinM lee_fin.
  apply: lee_wpmul2l; first by rewrite lee_fin.
  rewrite -(expansion_pointwise_sum expansion z) /Phi.
  apply: nonnegative_sum_mono=> i _.
  have laws := expansion_characteristic_laws expansion i.
  case: (pselect (A i z))=> Aiz.
    rewrite (characteristic_on_set laws Aiz) mulr1.
    have one : (1 <= u i y)%E.
      rewrite /u /=; case: (pselect (W y))=> [hW | notW]; last by exfalso; apply: notW; exists z.
      have [_ _ sub_i _] := hBf i.
      have fibre_z : mapping_fibre pm (Bf i) y z by split; [exact: sub_i | exact: pz].
      rewrite /menne_natural_fibre_sum.
      apply: le_trans (nonnegative_sum_term _ fibre_z).
      by rewrite dens_z lee_fin ler1n.
    by rewrite -{1}(mule1 (r i)%:E); apply: lee_wpmul2l=> //; rewrite lee_fin ltW.
  rewrite (characteristic_off_set laws Aiz) mulr0.
  by apply: mule_ge0=> //; rewrite lee_fin ltW.
rewrite (measure_with_density_laws Leb _ D) /measure_subset_upper_integral -eq_HL.
apply: le_trans (measure_upper_integral_monotone measure_H
  (g := partial_function_total (fun y => (c%:E * Phi y)%E)) _) _.
  have ae1 : measure_almost_everywhere HY (~` (D `\` Good)).
    by rewrite /measure_almost_everywhere setCK eq_HL; exact: good.
  have ae2 : measure_almost_everywhere HY (~` (pm @` N)).
    by rewrite /measure_almost_everywhere setCK eq_HL; exact: mk2_cut_null_projection.
  apply: (measure_almost_everywhere_mono measure_H _
    (measure_almost_everywhere_and measure_H ae1 ae2)).
  move=> y [notbad notN].
  case: (pselect (D y))=> Dy.
    exists (F y)%:E, (c%:E * Phi y)%E; split.
      by apply/(partial_function_zero_extension_on _ _ _ Dy); exact/real_total_integrand_graph.
    split=> //; apply: bound=> //.
    by apply: contrapT=> notG; apply: notbad.
  exists 0%E, (c%:E * Phi y)%E; split; first exact/(partial_function_zero_extension_off _ _ _ Dy).
  split=> //; apply: mule_ge0; first by rewrite lee_fin.
  exact: nonnegative_sum_nonnegative.
rewrite (measure_upper_integral_unique (measure_upper_integral_specification _ _)
  integral_cPhi.2.1).
apply: lee_wpmul2l; first by rewrite lee_fin.
rewrite -(measure_integral_unique (weighted_characteristic_expansion_integral measure_muK
  r_pos expansion) mk2_cut_psi_integral).
apply: nonnegative_sum_mono=> j _; apply: lee_wpmul2l; first by rewrite lee_fin ltW.
have [_ _ _ <-] := hBf j.
exact: mk2_cut_jacobian_upper.
Qed.

End GradientAreaFormula.

(** Source for [mk2_area_tilt_inequality_of_projection]: MK2, proof of
    Lemma 8.2(t), p. 38: the area-formula step (header) holds for every
    orthogonal projection p of R^n onto R^m and every m-plane T. Direct
    formalisation. *)
Theorem mk2_area_tilt_inequality_of_projection (R : realType) (m k : nat)
    (T : projection_grassmann R (m + k) m) (p : Hom (R_n R (m + k)) (R_n R m)) :
  euclidean_orthogonal_projections R (m + k) m p -> mk2_area_tilt_inequality T p.
Proof.
move=> p_orth U V K D F c open_U integral_V compact_K K_U c_ge0 F_ge0 good.
have [chi [Dchi [H [Kc [M0 [[open_H [K_H one_H]] [compact_Kc [Kc_U off_Kc]] _ _ _]]]]]] :=
  @allard_radial_smooth_localisation R (m + k) U K open_U compact_K K_U.
have H_Kc : H `<=` Kc.
  move=> x Hx; apply: contrapT=> outside.
  by have := (off_Kc x outside).1; rewrite (one_H x Hx)=> /eqP; rewrite oner_eq0.
have integral_Vc := allard_local_integral_cut open_U compact_Kc Kc_U integral_V.
have [t [borel_t tangent_t image_t]] :=
  allard_3_5_1_b_pushforward (leq_addr k m) (integral_varifold_rectifiable integral_Vc).
rewrite -(mk2_cut_squared_tilt T integral_V compact_Kc Kc_U K_H H_Kc).
exact: (mk2_cut_area_bound p_orth open_U integral_V compact_K compact_Kc Kc_U open_H K_H H_Kc
  borel_t tangent_t image_t c_ge0 F_ge0 good).
Qed.

Section GradientT.
Variables (R : realType) (m k : nat).
Local Notation E := (R_n R (m + k)).
Local Notation Em := (R_n R m).
Local Notation Ek := (R_n R k).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (m + k))).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Xk := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation G := (projection_grassmann R (m + k) m).
Local Notation GB := (grassmann_bundle R (m + k) m).
Local Notation pi := (@grassmann_bundle_point R (m + k) m).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation QQ Q := (menne_multiple_point_space Xk Q).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

(** Source for [mk2_area_tilt_inequality_of]: MK2, proof of Lemma 8.2(t),
    p. 38: the area-formula step for the projection p of 8.2(ii), which is
    an orthogonal projection of R^n onto R^m. Direct formalisation. *)
Theorem mk2_area_tilt_inequality_of (T : G) (p : Hom E Em) (q : Hom E Ek) :
  mk2_8_2_projections T p q -> mk2_area_tilt_inequality T p.
Proof.
move=> projections.
exact: mk2_area_tilt_inequality_of_projection
  (menne_projection_orthogonal (mk2_8_2_projections_menne projections)).1.
Qed.

(** Source for [mk2_8_2_t_of]: MK2, Lemma 8.2(t), p. 35, proof on p. 38:
    "There exists 1 ≤ Γ < ∞ determined by Q, m, n, L and γ such that,
    under the additional hypotheses of (s), for s ∈ (0, r/2] there holds
    ‖Dg‖^2_{2;0,s} ≤ Γ^2 Ξ(2s)", with Γ^2 = m Q (1 + L^2) + Δ and
    Δ = 4 m^2 Γ_(7) L^2 β(n) γ^{−2}, written m L^2 (4 m Nb γ^{−2} Γ_(7)).
    Direct formalisation, conditional on Menne (2012) 5.7 only: the
    area-formula step is [mk2_area_tilt_inequality_of]. *)
Theorem mk2_8_2_t_of :
  menne2012_5_7_statement R ->
  exists Nb : nat, (0 < Nb)%N /\
  forall (Q : nat) (L M delta : R), (0 < Q)%N -> 0 < L -> 1 <= M -> 0 < delta < 1 / 2 ->
  exists epsilon : R, 0 < epsilon <= 1 /\
  forall (gamma r : R) (h : \bar R) (T : G) (p : Hom E Em) (q : Hom E Ek) (U : set X)
      (V : set (Loc U) -> \bar R) (f : Em -> QQ Q) (g : Em -> Ek),
    0 < gamma <= epsilon -> mk2_8_2_data Q M delta r h T p q V ->
    mk2_8_2_centred gamma r T V -> mk2_8_2_height T V ->
    let C := menne_cylinder T 0 r h in
    let mu := local_varifold_weight V in
    let B := menne_3_15_bad_set mu (@allard_local_total_first_variation R (m + k) m U V)
      (menne_local_tilt T V) C r gamma in
    let A := C `\` B in
    let X0 := mk2_8_2_X mu p A Q in
    mk2_8_2_f_requirement mu p q A f -> mk2_8_2_g_requirement X0 f g ->
    mk2_8_2_s_hypotheses L delta r T mu X0 f ->
    forall s, 0 < s <= r / 2 ->
      (measure_with_density Leb (real_total_integrand (mk2_8_2_energy_density g))
          (metric_closed_ball (0%R : Xm) s) <=
        (m%:R * Q%:R * (1 + L ^+ 2) +
          m%:R * L ^+ 2 * (4 * m%:R * Nb%:R / gamma ^+ 2 * menne2012_gamma7 R m Q))%:E *
          mk2_8_2_Xi T V (2 * s))%E.
Proof.
move=> statement.
exact: (mk2_8_2_t_of_area statement mk2_area_tilt_inequality_of).
Qed.

End GradientT.
