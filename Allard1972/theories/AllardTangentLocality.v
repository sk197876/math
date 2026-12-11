(** Allard (1972), use of 3.3–3.5 in the local
    rectifiability and compactness arguments.
    Varifolds agreeing on an open neighbourhood give
    the same local tests, so their tangents and limiting
    disintegration there agree. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology sequences normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness MetricDensities MetricClosedBalls
  NormMetric EuclideanDistributionMeasureContext RealMetricBackground
  MeasureApproximateTangentUP PartialFunctionUP
  CompactSupportFunctionUP CompactSupportUniformBound HomeomorphismUP EquivariantPushforward
  DaniellSpacePushforward MeasureUP MeasureBasic MeasureRestriction
  MeasurePushforward MeasureIntegralUP SummableRealFunctionUP RadonMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardWeakConvergence AllardDisintegration AllardVarifoldBlowup
  AllardVarifoldTangents AllardLocalVarifoldSimilarity AllardLocalIntegralAgreement
  AllardLocalVarifoldRestriction AllardRectifiabilityCriterion
  AllardRectifiableVarifolds AllardImageVarifoldMaps.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Import numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentLocality.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation GA := (projection_grassmann R n k).
Local Notation WS := (allard_weak_space R GB).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation S := (real_line_metric R).
Local Notation KB := (@compactly_supported_continuous_functions R GB).
Local Notation KA := (@compactly_supported_continuous_functions R GA).
Variables (V V' : set GB -> \bar R) (G : set X) (a : X).
Hypotheses (is_V : is_varifold V) (is_V' : is_varifold V').
Hypotheses (open_G : open G) (a_G : G a).
Hypothesis agreement : forall A, A `<=` pi @^-1` G -> V A = V' A.
Local Notation mu := (varifold_weight V).
Local Notation mu' := (varifold_weight V').

Local Lemma allard_weight_agreement_near_point B : B `<=` G -> mu B = mu' B.
Proof. by move=> B_G; apply: agreement=> z Bz; exact: B_G. Qed.

Theorem allard_approximate_plane_locality (T : GA) :
  partial_function_graph (@approximate_tangent_plane R n k mu) a T <->
  partial_function_graph (@approximate_tangent_plane R n k mu') a T.
Proof.
have open_GN : @open XN G.
  exact: (@open_comp XN X id G
    (fun x _ => @euclidean_distribution_norm_to_inner R n x) open_G).
have density_for S :=
  @allard_density_local_agreement R XN k
    (measure_restrict mu (~` S)) (measure_restrict mu' (~` S))
    G a open_GN a_G
    (fun A A_G => allard_weight_agreement_near_point
      (subset_trans (@subIsetr X (~` S) A) A_G)) 0%E.
have cones : measure_approximate_tangent_cone (inner_norm_real_norm IP) mu k a =
    measure_approximate_tangent_cone (inner_norm_real_norm IP) mu' k a.
  apply/seteqP; split=> v hv S hS; apply: hv.
  - exact: (density_for S).2 hS.
  - exact: (density_for S).1 hS.
by rewrite !approximate_tangent_planeE cones.
Qed.

Local Lemma allard_supported_test_value_agreement (f : GB -> R) b :
  (forall z, ~ (pi @^-1` G) z -> f z = 0) ->
  is_measure_integral V (real_total_integrand f) b%:E ->
  radon_value V' f = b.
Proof.
move=> zero integral.
have open_bundle : open (pi @^-1` G).
  exact: ((continuousP pi).1 (@grassmann_bundle_point_continuous R n k) G open_G).
have same := @allard_local_integral_agreement R GB (pi @^-1` G) f V V'
  (varifold_measure is_V) (varifold_measure is_V')
  (radon_open_measurable (varifold_radon is_V) open_bundle)
  (radon_open_measurable (varifold_radon is_V') open_bundle) agreement zero b%:E.
exact: radon_valueP (same.1 integral).
Qed.

Theorem allard_disintegration_quotient_locality beta :
  KA beta ->
  \forall r \near 0^'+, varifold_quotient V a beta r = varifold_quotient V' a beta r.
Proof.
move=> compact_beta.
have [e e0 inside] := (metricType_numDomainType.nbhs_mdistP a G).1
  (open_nbhs_nbhs (conj open_G a_G)).
have [M [_ bound]] := compact_support_uniform_bound compact_beta.
pose f (z : GB) := beta z.2.
have continuous_f : continuous (f : GB -> S).
  move=> z; exact: (continuous_comp (@grassmann_bundle_plane_continuous R n k z)
    (compact_beta.1 z.2)).
have near_small : \forall r \near 0^'+, r < e.
  by near=> r; near: r; exact: nbhs_right_lt e0.
apply: (filterS _ near_small)=> r re.
have C_G : metric_closed_ball a r `<=` G by move=> x Cx; exact: inside x (le_lt_trans Cx re).
have integral := @allard_ball_integral_exists R n k V is_V f M a r continuous_f
  (fun z => bound z.2).
pose cut (z : GB) := if `[< metric_closed_ball a r z.1 >] then f z else 0.
have zero z : ~ (pi @^-1` G) z -> cut z = 0.
  move=> exterior; rewrite /cut asboolF //.
  by move=> Cz; apply: exterior; exact: C_G.
have eq_radon := @allard_supported_test_value_agreement cut _ zero integral.
have same_int : varifold_ball_integral V a r f = varifold_ball_integral V' a r f.
  change (varifold_ball_integral V a r f = radon_value V' cut).
  exact: esym eq_radon.
by rewrite /varifold_quotient -/f same_int (allard_weight_agreement_near_point C_G).
Unshelve. all: by end_near.
Qed.

Theorem allard_tangent_locality W :
  varifold_tangents V a W -> varifold_tangents V' a W.
Proof.
move=> tangent.
have [is_W [c [c0 infinite weak]]] :=
  (@varifold_tangents_blowup R n k V a W is_V).1 tangent.
apply/(@varifold_tangents_blowup R n k V' a W is_V'); split=> //.
exists c; split=> //.
apply: (allard_2_6_2_b _ _).2=> phi compact_phi.
have [e e0 inside] := (metricType_numDomainType.nbhs_mdistP a G).1
  (open_nbhs_nbhs (conj open_G a_G)).
have compact_bases : compact (pi @` real_function_support phi).
  exact: (continuous_compact (continuous_subspaceT (@grassmann_bundle_point_continuous R n k)) compact_phi.2).
have [m support_bound] := allard_compact_origin_ball compact_bases.
pose b : R := m%:R/e.
have /cvgryPgt /(_ b) eventual_large := infinite.
have radon_agree : \forall i \near \oo,
    radon_value (varifold_blowup V' a (c i)) phi = radon_value (varifold_blowup V a (c i)) phi.
  apply: (filterS _ eventual_large)=> i bi.
  pose pull (z : GB) := phi ((c i) *: (z.1-a), z.2).
  have homeo := @allard_bundle_similarity_homeomorphism R n k (c i) a (c0 i).
  have compact_pull : KB pull.
    exact: (@compactly_supported_compose R GB GB _ (homeomorphism_continuous homeo)
      (homeomorphism_with_inverse_proper homeo) phi compact_phi).
  have zero z : ~ (pi @^-1` G) z -> pull z = 0.
    move=> outside; rewrite /pull.
    apply: (@real_function_zero_off_support R GB phi _)=> at_z.
    apply: outside; apply: inside.
    have scaled := support_bound _ (imageP pi at_z).
    change (is_true (mdist (0:X) ((c i) *: (z.1-a) : X) <= m%:R)) in scaled.
    rewrite inner_metric_distanceE sub0r inner_normN inner_normZ (gtr0_norm (c0 i)) in scaled.
    change (is_true (mdist a (z.1:X) < e)).
    rewrite inner_metric_distanceE -[a-z.1]opprB inner_normN -(ltr_pM2l (c0 i)).
    apply: le_lt_trans scaled _.
    by move: bi; rewrite /b ltr_pdivrMr.
  have integral := radon_value_integral (varifold_measure is_V) (varifold_radon is_V) compact_pull.
  have same := @allard_supported_test_value_agreement pull _ zero integral.
  by rewrite !varifold_blowup_radon_value // same.
have convergence := (allard_2_6_2_b _ _).1 weak phi compact_phi.
move=> A near_A.
have eventually_A := convergence A near_A.
apply: (filterS _ (filterI radon_agree eventually_A))=> i [agrees at_i].
change (A (radon_value (varifold_blowup V' a (c i)) phi)).
by rewrite agrees.
Qed.

End TangentLocality.
