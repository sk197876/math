(** Federer (1969), 4.2.26, p. 431. The Hausdorff inequality
    with the actual ordinary and modular variations in Euclidean
    space. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness NormMetric
  NormalTopCoefficient CurrentSpaces CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed IntegralCurrentClassesUP
  FlatChainsModNuSplit HausdorffMeasure MetricDensities PartialFunctionUP
  MeasurePushforward NuRepresentativeMass NuRepresentativeVariation
  NuRepresentativeHausdorffInequality.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [federer_4_2_26_hausdorff_inequality]: for every
    subset of the locus of ordinary density at least one, its
    Hausdorff measure is bounded by the sum of ordinary variation
    divided by nu and modular variation, Federer 4.2.26, p. 431. *)
Theorem federer_4_2_26_hausdorff_inequality (R : realType)
    (h2 : (1 + 1 : R) != 0) n m (nu : nat) :
  let U := @setT (R_n R n) in
  let hU := @normal_top_base_interior R n in
  let XT := real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)) in
  let H := @hausdorff_measure R (inner_metric_space
    (@euclidean_inner_productP R n)) m in
  (0 < nu)%N ->
  forall (S : @current_space R h2 n U hU m)
      (hS : @is_integration_representable_current R h2 n m U hU S)
      (W : set XT),
    let G := @CurrentOpenAmbientVariation.value R h2 n m U hU S hS in
    @is_rectifiable_current R h2 n U hU m S ->
    (forall x, W x -> exists t : \bar R,
      partial_function_graph (@metric_density R XT m G) x t /\ (1 <= t)%E) ->
    (H W <= (((nu%:R : R)^-1)%:E) * G W +
      measure_pushforward (@set_val XT U) (@nu_variation R h2 n U hU nu m S)
        W)%E.
Proof.
move=> U hU XT H hnu S hS W G hRect hW.
apply: (@nu_hausdorff_inequality_from_representative_variation R h2 n m
  U hU nu hnu _ S hS W hRect hW).
move=> T hT hRep.
exact: (@federer_4_2_26_representative_ambient_variation_eq R h2 n
  U hU nu m T hT hRep.1
  (@federer_4_2_26_representative_mass R h2 n m nu T hnu hRep)).
Qed.
