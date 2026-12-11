(** Federer (1969), 4.2.25, p. 423. Extracting a single integer
    layer from a top integral current splits its boundary mass.
    The signed and variation identities of 4.5.9 (13), p. 489,
    are used on the unit height band and its complement. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype lra.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanLebesgueDimensions
  ScalarEuclideanApproximateLimits LebesgueScalarMeasure RealMetricBackground
  CurrentSpaces CurrentBoundary CurrentPointEvaluation CurrentMassUP
  CurrentMassSealed CurrentMassBasic
  CurrentIntegrationCriterion CurrentVariationSubadditive
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  ExtendedSupremumUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  PartialExtendedOrderLoci ExtendedRealOrderTopology MeasureIntegralUP
  MeasureIntegralComparison MeasureIntegralUniqueness SummableRealFunctionUP
  TopologicalBorel FlatChainApproximationDecomposition NormalTopCoefficient
  SubgraphCurrentStatement SubgraphHeightLevelPushforward
  SubgraphHeightSliceEndpoint SubgraphHeightSignedEndpoint
  SubgraphLevelVariationBorel SubgraphHeightCoarea
  IndecomposableTopUnitInterval.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableTopBoundaryMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R 1)).
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C m := (@current_space R h2 n setT hV m).
Local Notation cv := (@current_value R h2 n setT hV d).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation M := (@CurrentMass.value R h2 n d setT hV).
Local Notation rep :=
  (@is_integration_representable_current R h2 n d setT hV).
Local Notation var B hB :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV B hB).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (lebesgue_scalar_is_measure R).
Local Notation I := (`] (0 : R), 1 [ : set (real_line_metric R)).
Local Notation ER := (extended_real_line R).
Local Notation outside g := (partial_function_zero_extension (0 : ER) (~` I) g).
Local Notation hyp f T := (@subgraph_current_hypotheses R h2 n T f).
Local Notation level f hHyp s := (@subgraph_height_level_current R h2 n f
  (let: And3 hf _ _ := hHyp in hf) s).
Local Notation sigma := (@subgraph_level_variation R h2 d).

(** Source for [indecomposable_level_boundary_representable]: the
    level boundaries of Federer 4.5.9 (12), p. 489, are represented
    by integration for almost all scalar heights. The R^1 and scalar
    conventions agree by the measure identity of 2.6.5, p. 119. *)
Local Lemma indecomposable_level_boundary_representable
    (f : Z -> R) (T : C n) (hHyp : hyp f T) :
  measure_almost_everywhere Leb [set s : R | rep (bd (level f hHyp s))].
Proof.
pose P : set Y := [set y | rep (bd (level f hHyp (y ord0)))].
have hP : measure_almost_everywhere (@euclidean_lebesgue_measure R 1) P.
  exact: (@subgraph_height_level_boundary_representable R h2 d f T hHyp).
have e s : euclidean_one_embed s ord0 = s := @euclidean_one_embedK R s.
have hPre : (@euclidean_one_embed R) @^-1` (~` P) =
    ~` [set s : R | rep (bd (level f hHyp s))].
  apply: funext => s; apply: propext.
  by rewrite /P /= e.
move: hP; rewrite /measure_almost_everywhere
  (@euclidean_one_embed_measure_preimage R (~` P)) hPre.
by [].
Qed.

(** Source for [indecomposable_top_boundary_mass_split]: the first
    integer layer on (0,1) and the residual current split the normal
    mass in the top-dimensional assertion of Federer 4.2.25, p. 423.
    This is the boundary part. The variation identity bounds the
    mass of the residual signed integral, and the triangle
    inequality of 4.1.7, p. 358, supplies the other bound. *)
Theorem indecomposable_top_boundary_mass_split (f : Z -> R) (T Q : C n)
    (hHyp : hyp f T) :
  (M (bd T) < +oo)%E ->
  (forall s : R, 0 < s -> s < 1 -> level f hHyp s = Q) ->
  (M (bd Q) < +oo)%E /\
  M (bd T) = (M (bd Q) + M (bd ((T - Q)%R)))%E.
Proof.
move=> hFinite hLayer.
have hLayerOn s : I s -> level f hHyp s = Q.
  by rewrite /= in_itv /= => /andP [hs hs']; exact: hLayer.
have hAE := indecomposable_level_boundary_representable hHyp.
have hQ : rep (bd Q).
  have [s [hs hs' hRep]] := @flat_chain_approximation_ae_point R
    [set s : R | rep (bd (level f hHyp s))] 0 1 hAE ltr01.
  change (rep (bd (level f hHyp s))) in hRep.
  by rewrite (hLayer s hs hs') in hRep.
have hTotal Q' (hQ' : rep Q') : var Q' hQ' setT = M Q'.
  exact: (@current_open_ambient_variation_total R h2 n d setT hV Q' hQ').
have hLevelMass s (hS : rep (bd (level f hHyp s))) :
    sigma (bd (level f hHyp s)) setT = M (bd (level f hHyp s)).
  by rewrite (subgraph_level_variation_represented hS) hTotal.
have [_ _ hNormal] := hHyp.
have hBorel : @borel_set EZ setT := open_borel_set (@openT EZ).
pose G (s : R) := sigma (bd (level f hHyp s)) setT.
have hMassIntegral := @federer_4_5_9_13_variation R h2 d f T hHyp
  hNormal.2 setT hBorel.
have [m [_ hm]] := @current_finite_mass_value R h2 n d setT hV (bd T) hFinite.
rewrite hTotal hm in hMassIntegral.
have [massIn [massOut [hMassIn [hMassOut hMassSplit]]]] :=
  @indecomposable_unit_interval_split_finite R (partial_function_total G)
    m hMassIntegral.
have hGIn s : I s -> G s = M (bd Q).
  move=> hs; rewrite /G (hLayerOn s hs).
  by rewrite (subgraph_level_variation_represented hQ) hTotal.
have hConstMass := @indecomposable_unit_interval_nonnegative_integral R
  G (M (bd Q)) (current_mass_nonnegative (bd Q)) hGIn.
have eMassQ := measure_integral_unique hConstMass hMassIn.
have hResidual : (M (bd ((T - Q)%R)) <= massOut%:E)%E.
  apply: (extended_supremum_least
    (@CurrentMass.laws R h2 n d setT hV (bd ((T - Q)%R)))).
  move=> z [psi [hUnit <-]].
  pose a (s : R) := cv (bd (level f hHyp s)) psi.
  have hI := @federer_4_5_9_13_signed R h2 d f T hHyp psi.
  have [u [v [hIn [hOut hSplit]]]] :=
    @indecomposable_unit_interval_split_finite R (real_total_integrand a)
      (cv (bd T) psi) hI.
  have hAIn s : I s -> a s = cv (bd Q) psi.
    by move=> hs; rewrite /a (hLayerOn s hs).
  have hConst := @indecomposable_unit_interval_signed_integral R a
    (cv (bd Q) psi) hAIn.
  have eU := EFin_inj (measure_integral_unique hConst hIn).
  have eResidual : cv (bd ((T - Q)%R)) psi = v.
    change (@current_point_evaluation R h2 n d setT hV psi
      (bd ((T - Q)%R)) = v).
    rewrite !linearB.
    change (cv (bd T) psi - cv (bd Q) psi = v).
    by lra.
  have hPoint : measure_almost_everywhere Leb
      (partial_extended_le_locus (outside (real_total_integrand a))
        (outside (partial_function_total G))).
    apply: (measure_almost_everywhere_mono hLeb _ hAE) => s hs.
    case: (pselect (I s)) => hS.
    - have hOff : ~ (~` I) s by move=> h; exact: h hS.
      exists 0%E, 0%E; split.
        by apply/(partial_function_zero_extension_off _ _ _ hOff).
      split; first by apply/(partial_function_zero_extension_off _ _ _ hOff).
      exact: lexx.
    - exists (a s)%:E, (G s); split.
        apply/partial_function_zero_extension_graph; left; split.
          exact: hS.
        exact/real_total_integrand_graph.
      split.
        by apply/partial_function_zero_extension_graph; left; split.
      change (rep (bd (level f hHyp s))) in hs.
      rewrite /G (hLevelMass s hs).
      exact: (@current_mass_unit_test_upper R h2 n d setT hV
        (bd (level f hHyp s)) psi hUnit).
  have hUpper := measure_integral_monotone hLeb hOut hMassOut hPoint.
  by rewrite eResidual.
split; first by rewrite eMassQ ltry.
have eSum : bd Q + bd ((T - Q)%R) = bd T.
  by rewrite linearB addrC subrK.
have hTriangle := @current_mass_subadditive R h2 n d setT hV
  (bd Q) (bd ((T - Q)%R)).
rewrite eSum in hTriangle.
apply/eqP; rewrite eq_le hTriangle /=.
rewrite eMassQ hm hMassSplit EFinD.
exact: (leeD (lexx _) hResidual).
Qed.
End IndecomposableTopBoundaryMass.
