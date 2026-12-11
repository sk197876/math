(** Federer (1969), 4.5.9(30)(I)–(II), pp. 485 and 502.
    The variation of the base boundary is absolutely continuous with
    respect to Lebesgue measure precisely when the core over each
    Lebesgue null set has zero Hausdorff measure. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  EuclideanLebesgueDimensions
  CurrentDomain CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP MeasureUP MeasureBasic
  MeasureDensity MeasureDensityNullSets MeasurePushforward MeasureRestriction
  HausdorffMeasure EuclideanFullDomainMeasure OpenCurrentDensityUP
  CurrentRepresentedDensityVariation
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopCoefficient
  NormalTopBoundaryValue SubgraphCurrentHead SubgraphCurrentStatement
  SubgraphCurrentBoundary SubgraphNormalTopInputs SubgraphVerticalVariationEquality
  SubgraphSmoothingMassEndpoint SubgraphCoreOpenCutContraction
  SubgraphCoreCoareaTailFromVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AbsoluteContinuity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation N := (n + 1)%N.
Local Notation Z := (R_n R n).
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R N))).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation vertical := (@normal_top_last_current R h2 d).
Local Notation p := (@normal_top_projection R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation H := (@hausdorff_measure R X n).
Local Notation rep j := (@is_integration_representable_current R h2 N j setT hU).
Local Notation gamma j P hP :=
  (@CurrentOpenAmbientVariation.value R h2 N j setT hU P hP).
Local Notation gammaB T hB :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV (bd T) hB).

(** Source for [subgraph_vertical_variation_null]: the vertical
    contraction has zero variation on a null set for the subgraph
    variation, as used in Federer 4.5.9(30) on p. 502. Its variation
    is the measure with the contracted density from 4.1.7. *)
Local Lemma subgraph_vertical_variation_null (P : @current_space R h2 N setT hU n)
    (hP : rep n P) (hVt : rep d (vertical P)) (A : set XT) :
  gamma n P hP A = 0%E -> gamma d (vertical P) hVt A = 0%E.
Proof.
rewrite !current_open_ambient_variation_actual /measure_pushforward => hA.
have [hW hDensity] := @subgraph_core_smooth_contraction_variation R h2 N 1 d
  setT hU (@normal_top_last_form R h2 n) P hP.
have eProof : hW = hVt := Prop_irrelevance _ _.
subst hW.
have hMeasure := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N n setT hU P hP)).
exact: (measure_density_null_set hMeasure hDensity hA).
Qed.

(** Source for [federer_4_5_9_30_i_ii]: the equivalence of (I) and
    (II) of Federer 4.5.9(30), p. 485. Apply (5), (10) and (11) as
    on p. 502. The same two conditions apply in dimension one. *)
Theorem federer_4_5_9_30_i_ii (T : C) (f : Z -> R)
    (hHyp : @subgraph_current_hypotheses R h2 n T f)
    (hB : @is_integration_representable_current R h2 n d setT hV (bd T)) :
  (forall W : set EZ, Leb W = 0%E -> gammaB T hB W = 0%E) <->
  (forall W : set EZ, Leb W = 0%E ->
    H (subgraph_current_core f `&` (p @^-1` W)) = 0%E).
Proof.
have [hS hUpper] := @federer_4_5_9_11_positive R h2 d f T hB hHyp.
have hCore := @federer_4_5_9_5 R h2 d T f hHyp hS.
have [hB' [hVt hVertical]] := @federer_4_5_9_10_vertical R h2 d f T hHyp.
have eProof : hB' = hB := Prop_irrelevance _ _.
subst hB'.
split => h W hW.
- have hLe := hUpper W; rewrite hW (h W hW) adde0 in hLe.
  have hZero : gamma n (S f) hS (p @^-1` W) = 0%E.
    apply/eqP; rewrite eq_le hLe andTb.
    exact: (measure_nonnegative (current_open_ambient_variation_measure hS)).
  by rewrite hCore /measure_restrict in hZero.
- rewrite -hVertical /measure_pushforward.
  apply: (@subgraph_vertical_variation_null (S f) hS hVt (p @^-1` W)).
  by rewrite hCore /measure_restrict; exact: h.
Qed.

(** Source for [subgraph_sobolev_lebesgue_boundary_absolute]: the
    last step of (VI) implies (I) in Federer 4.5.9(30), p. 503.
    Once the limit of the boundary has a Lebesgue density, (I)
    follows from the mass formula of 4.1.7. *)
Lemma subgraph_sobolev_lebesgue_boundary_absolute (T : C)
    (hB : @is_integration_representable_current R h2 n d setT hV (bd T))
    (xi : @current_domain R n setT -> exterior_power Z d) :
  @is_locally_integrable_open_current_density R h2 n d setT
    (@euclidean_full_domain_measure R n) xi ->
  @is_current_integration_representation R h2 n d setT hV (bd T)
    (@euclidean_full_domain_measure R n) xi ->
  forall W : set EZ, Leb W = 0%E -> gammaB T hB W = 0%E.
Proof.
move=> hField hRep W hW.
have [hm hRadon] := @euclidean_full_domain_measure_laws R n.
have hVar := @current_represented_original_variation R h2 n d setT hV
  (@euclidean_full_domain_measure R n) hm hRadon xi hField (bd T) hRep hB.
rewrite current_open_ambient_variation_actual hVar /measure_pushforward.
apply: (measure_density_null_set hm (measure_with_density_laws _ _)).
by rewrite -(@euclidean_full_domain_measure_ambient R n) in hW.
Qed.

End AbsoluteContinuity.
