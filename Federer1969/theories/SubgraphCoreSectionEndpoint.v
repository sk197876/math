(** Federer (1969), 4.5.9 (14), p. 493. Use the exact core
    variation of (5) with the checked local integrality, height
    slices and coarea in (4), (12) and (13). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentDegreeTransport
  IntegralCurrentClassesUP IntegralCurrentLocalClasses HausdorffMeasure
  MeasureRestriction MeasureIntegralUP PartialFunctionBasic
  TopologicalBorel LebesgueScalarMeasure NormalTopSlabForm NormalTopCoefficient
  SubgraphCurrentHead SubgraphCurrentStatement SubgraphCurrentBoundary
  SubgraphSmoothingMassEndpoint SubgraphHeightSliceCurrent
  SubgraphHeightSliceMap
  SubgraphHeightSliceEndpoint SubgraphCoreSectionGeometry
  SubgraphCoreSectionIntegral SubgraphCoreSectionMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreSectionEndpoint.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation m := (d + 1)%N.
Local Notation N := (n + 1)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation CX r := (@current_space R h2 N setT hU r).
Local Notation CB r := (@current_space R h2 n setT hV r).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation rep r :=
  (@is_integration_representable_current R h2 N r setT hU).
Local Notation repB := (@is_integration_representable_current R h2 n d setT hV).
Local Notation gamma r Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 N r setT hU Q hQ).
Local Notation gammaB Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV Q hQ).
Local Notation LocR r := (@is_locally_rectifiable_current R h2 N setT hU r).
Local Notation tr r u := (@current_degree_transport R h2 N setT hU r u).

(** Source for [subgraph_core_section_transport_rectifiable]: the
    original locally rectifiable S of Federer 4.5.9 (4), p. 482,
    has the identical property when its degree is written d+1. *)
Local Lemma subgraph_core_section_transport_rectifiable a b (e : a = b)
    (Q : CX a) : LocR a Q -> LocR b (tr a b e Q).
Proof. by case: b / e. Qed.

(** Source for [subgraph_core_section_transport_variation]: the
    actual variation (5) is invariant under the degree equality
    used in the height slice of Federer 4.5.9 (14), p. 493. *)
Local Lemma subgraph_core_section_transport_variation a b (e : a = b)
    (Q : CX a) (hQ : rep a Q) (hB : rep b (tr a b e Q)) :
  gamma b (tr a b e Q) hB = gamma a Q hQ.
Proof. by case: b / e in hB *; rewrite (Prop_irrelevance hB hQ). Qed.

Variables (T : CB n) (f : Z -> R).
Hypothesis hHyp : @subgraph_current_hypotheses R h2 n T f.
Local Notation S := (@subgraph_current_boundary R h2 n f).
Local Notation S0 := (@subgraph_boundary_height_current R h2 d f).
Local Notation hFlat := (@subgraph_boundary_height_flat R h2 d f T hHyp).

(** Source for [subgraph_core_section_14_of_core_variation]: the
    Borel-indicator form of Federer 4.5.9 (14), p. 493. Its single
    premise beyond the original data and the checked (4),(12),(13)
    is the exact Hausdorff variation identity of (5). *)
Lemma subgraph_core_section_14_of_core_variation (hS : rep n S)
    (hB : repB (bd T)) (W : set EZ) :
  gamma n S hS = measure_restrict (@hausdorff_measure R X n)
    (subgraph_current_core f) -> borel_set W ->
  is_measure_integral (@lebesgue_scalar_measure R) (partial_function_total
    (fun s : R => @hausdorff_measure R Z d (W `&` [set x : Z |
       (subgraph_current_lower f x <= s%:E)%E /\
       (s%:E <= subgraph_current_upper f x)%E]))) (gammaB (bd T) hB W).
Proof.
move=> h5 hW.
apply: (@subgraph_core_section_integral_of_slice R h2 d T f hHyp hB W _ hW).
have hRect := locally_integral_current_is_rectifiable
  (@federer_4_5_9_4 R h2 n f T hHyp).
have hRect0 : LocR m S0 := subgraph_core_section_transport_rectifiable
  (esym (addn1 d)) hRect.
have hS0 : rep m S0.
  rewrite /subgraph_boundary_height_current.
  generalize (esym (addn1 d)); move=> e.
  (* The equality acts by the identity on the original current. *)
  have hTransport a b (e' : a = b) (P : CX a) : rep a P -> rep b (tr a b e' P).
    by case: b / e'.
  exact: (hTransport n m e S hS).
have h5' := @subgraph_core_section_transport_variation n m
  (esym (addn1 d)) S hS hS0.
have eH := congr1 (@hausdorff_measure R X) (addn1 d).
rewrite h5 -eH in h5'.
exact: (@subgraph_core_section_measure R h2 N d hU (@subgraph_height_map R n)
  (@subgraph_core_section_height_lipschitz R d)
  (@subgraph_height_map_local_lipschitz R n) S0 hFlat (subgraph_current_core f)
  hS0 h5' hRect0
  (@subgraph_boundary_height_slice_representable R h2 d f T hHyp)).
Qed.

End SubgraphCoreSectionEndpoint.
