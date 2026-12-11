(** Federer (1969), 4.5.9(5), p. 492. The actual scalar density of
    the plain lower contraction is positive almost everywhere for
    its variation, by the two registered identities (6) and (9). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerNorm NormMetric HilbertFormCompactness
  RealMetricBackground
  AlternatingForms AlternatingZero AlternatingPairing Bilinear
  CurrentSpaces CurrentDomain CurrentContraction
  CurrentDegreeTransport CurrentConstantFields CurrentZeroCovectorMaps
  CurrentScalarCutoffs CurrentScalarCutoffFormTest CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP SmoothTestSpaces SmoothTestEvaluation
  SmoothCompactSet MapSliceBallForm MultivectorDualSealed
  BoundaryRectifiabilityBallSlice BoundaryRectifiabilityLocalReplacement
  NormalTopSlab NormalTopSlabForm NormalTopForms
  NormalTopStatement NormalTopFunctional NormalTopCoefficient
    NormalTopIntegrable
  NormalTopDensityInner NormalTopDensityFamily
  MeasureUP MeasureBasic MeasurePushforward MeasureIntegralUP MeasureAlmostUP
  MeasureAlmostBasic MeasurableFunctionUP
  RadonMeasureUP RadonBorelRegularity ContinuousRealIntegrandMeasurable
  RadonWeightedPushforwardIntegral SummableRealFunctionUP
  SubgraphCurrentStatement SubgraphCurrentBoundary SubgraphBetaBaseLimit
  SubgraphTopProjectedAction SubgraphLowerVariationEqualities
  SubgraphCorePositiveHorizontalDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreHorizontalSign.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := (j.+1).
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n+1)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation CB := (@current_space R h2 n setT hV n).
Local Notation DT k := (@current_test_space R h2 n setT hV k).
Local Notation tval k := (@current_test_value R h2 n setT hV k).
Local Notation hE k := (@current_smooth_space_laws R h2 n setT hV k).
Local Notation UT := (current_domain R (n+1) setT).
Local Notation p := (@normal_top_projection R n).
Local Notation pU := (fun x : UT => p (set_val x)).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation unit := (@normal_top_unit_vector R n).
Local Notation ed := (@MultivectorDual.evaluation R X 0).
Local Notation edB := (@MultivectorDual.evaluation R Z n).
Local Notation zf := (@current_scalar_zero_form R (n+1)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation K i := (@closed_ball_index R n 0 (i%:R)).
Local Notation E := (@subgraph_base_euclidean_current R h2 n).
Local Notation S f := (@subgraph_current_boundary R h2 n f).
Local Notation const := (@current_constant_form R h2 (n+1) setT hU n
  (@normal_top_lower_covector R h2 n)).
Local Notation Q f := (@current_contraction R h2 (n+1) n 0 setT hU const
  (@current_degree_transport R h2 (n+1) setT hU n (n+0)
    (esym (addn0 n)) (S f))).
Local Notation var f := (@normal_top_variation R h2 n 0 (Q f)).
Local Notation den f := (@normal_top_density R h2 n 0 (Q f)).
Local Notation sigma f x := (ed (den f x) (zf 1)).

(** Source for [subgraph_core_horizontal_nonnegative_plateau]: a
    nonnegative top coefficient equal to one on the exhaustion ball
    is obtained by squaring an ordinary compact scalar cutoff. This
    supplies the tests for the sign of the projection on p. 492. *)
Local Lemma subgraph_core_horizontal_nonnegative_plateau (i : nat) :
  exists phi : DT n, (forall x, 0 <= coef phi x) /\
    (forall x, smooth_compact_carrier (K i) x -> coef phi x = 1).
Proof.
have [w hw] := @normal_top_volume_smooth R h2 j.
have [gamma [W [_ [hK [_ hG]]]]] := @current_compact_scalar_cutoff R h2 n setT
  hV (K i).
pose phi := @current_scalar_cutoff_form_test R h2 n n setT hV.
pose psi := phi (smooth_test_inclusion (hE n) (phi w gamma)) gamma.
pose c x := zero_form_value (tval 0 gamma x).
have e x : coef psi x = c x * c x.
  change (edB unit (tval n (phi (smooth_test_inclusion (hE n) (phi w gamma))
    gamma) x) = c x * c x).
  rewrite /phi (@current_scalar_cutoff_form_test_values R h2 n n setT hV _ gamma
    x Logic.I).
  change (edB unit (c x *: tval n (phi w gamma) x) = c x * c x).
  rewrite /phi (@current_scalar_cutoff_form_test_values R h2 n n setT hV w gamma
    x Logic.I) hw.
  rewrite scalerA.
  have he := @normal_top_volume_unit R h2 j.
  rewrite MultivectorDual.laws in he.
  rewrite MultivectorDual.laws (linZ ((@pairing_bilinear R Z R^o n).2 _)) he.
  change ((c x * c x) * 1 = c x * c x).
  by rewrite mulr1.
exists psi; split.
- by move=> x; rewrite e -expr2 sqr_ge0.
move=> x hx; by rewrite e /c (hG _ (hK _ hx)) zero_formK mulr1.
Qed.

(** Source for [subgraph_core_horizontal_positive_density]: the
    positive scalar density of the actual zero-current contraction
    that is integrated over the endpoint ball on p. 492. *)
Theorem subgraph_core_horizontal_positive_density (T : CB) f :
  @subgraph_current_hypotheses R h2 n T f ->
  measure_almost_everywhere (var f) [set x : UT | sigma f x = 1].
Proof.
move=> hHyp.
have [hQ eQ] := @federer_4_5_9_9 R h2 n f T hHyp.
have hN := @NormalisedCurrent.laws R h2 (n+1) 0 setT hU (Q f) hQ.
have hLaw := normalised_distribution_representation_laws hN.
have hMu : is_measure (var f) by rewrite (normal_top_variation_represented hQ);
  exact: distribution_representation_measure hLaw.
have hr : is_radon_measure (var f) by rewrite (normal_top_variation_represented
  hQ);
  exact: distribution_representation_radon hLaw.
have hImage : measure_pushforward pU (var f) = Leb.
  rewrite (normal_top_variation_represented hQ).
  rewrite current_open_ambient_variation_actual in eQ.
  exact eQ.
have [phi hPhi] := choice subgraph_core_horizontal_nonnegative_plateau.
pose g i x := coef (phi i) (pU x).
apply: (@subgraph_core_horizontal_signed_density_one R UT (var f)
  (fun x => sigma f x) g hMu).
- apply: (measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true
  hMu))=> x _.
  apply: le_trans (ler_norm _) _.
  have hb := @normal_top_zero_pairing_bound R h2 j (Q f) hQ x 1.
  by rewrite normr1 in hb.
- move=> i x; exact: (hPhi i).1.
- move=> x.
  pose a := inner_norm (@euclidean_inner_productP R n) (pU x).
  pose i := Num.bound a.
  have hi : a < i%:R := archi_boundP (inner_norm_nonnegative _ _).
  have hx : smooth_compact_carrier (K i) (pU x).
    by rewrite /closed_ball_index /= /ball_distance subr0; exact: ltW hi.
  by exists i; rewrite /g (hPhi i).2 // ltr01.
move=> i.
pose a := @current_value R h2 n setT hV n E (phi i).
have hL := @subgraph_base_euclidean_action R h2 n (phi i).
have hGCont : continuous (g i : UT -> real_line_metric R).
  move=> x; exact: (continuous_comp (@normal_top_lower_continuous R n x)
    (@normal_top_coefficient_continuous R h2 n (phi i) (pU x))).
have hM := @continuous_real_integrand_measurable R UT (var f) (g i)
  hMu (radon_borel_regular hMu hr) hGCont.
have hG : is_measure_integral (var f) (real_total_integrand (g i)) a%:E.
  apply: (@real_total_pushforward_integral_iff R UT Z (var f) hMu pU (coef (phi
    i)) hM a%:E).2.
  by rewrite hImage.
have hSigned := (@federer_4_5_9_6 R h2 n f T hHyp (phi i)).2.
have e : (fun x : UT => ed (den f x) (zf (g i x))) =
    (fun x => sigma f x * g i x).
  apply: funext=> x.
  have ez : zf (g i x) = g i x *: zf 1.
    rewrite -linearZ; change (zf (g i x) = zf (g i x * 1)).
    by rewrite mulr1.
  by rewrite ez linearZ /= mulrC.
exists a; split; first exact hG.
by rewrite -e.
Qed.
End SubgraphCoreHorizontalSign.
