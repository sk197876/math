(** Federer (1969), 4.5.9 (14), p. 493. Transport the original
    height-slice variations through the affine height isometry,
    and use (13) for the integral against the base boundary. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentVariationCongruence
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasurePushforward
  MeasureIntegralUP MeasureIntegralAlmostEquality PartialFunctionBasic
  TopologicalBorel HausdorffMeasure MappingMultiplicity
  EuclideanLebesgueDimensions LebesgueScalarMeasure SlicePropertiesRestriction
  NormalTopSlab NormalTopSlabForm NormalTopCoefficient SubgraphCurrentHead
  SubgraphCurrentStatement SubgraphHeightSliceMap SubgraphHeightSliceCurrent
  SubgraphHeightBoundarySlice SubgraphHeightSliceEndpoint
  SubgraphHeightEmbedPushforward SubgraphHeightVariationTransport
  SubgraphHeightLevelPushforward SubgraphLevelVariationBorel
  SubgraphHeightCoarea SubgraphHeightIntegralCoordinate
  SubgraphCoreSectionGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreSectionIntegral.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation N := (n + 1)%N.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R 1)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C m := (@current_space R h2 n setT hV m).
Local Notation CX m := (@current_space R h2 N setT hU m).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation rep := (@is_integration_representable_current R h2 n d setT hV).
Local Notation repX := (@is_integration_representable_current R h2 N d setT hU).
Local Notation gamma Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV Q hQ).
Local Notation gammaX Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 N d setT hU Q hQ).
Local Notation H := (@hausdorff_measure R X d).
Local Notation h := (@subgraph_height_map R n).
Local Notation p := (@normal_top_projection R n).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R 1).

Variables (T : C n) (f : Z -> R).
Hypothesis hHyp : @subgraph_current_hypotheses R h2 n T f.
Local Notation Ss := (@subgraph_boundary_height_slice R h2 d f T hHyp).
Local Notation hf := (let: And3 hf _ _ := hHyp in hf).
Local Notation level s := (@subgraph_height_level_current R h2 n f hf s).
Local Notation embed s := (@subgraph_height_embed_pushforward R h2 n d s).

(** Source for [subgraph_core_section_original_slice]: the analytic
    fibre variation used in Federer 4.5.9 (14), p. 493, written on
    the original ambient slice of 4.3.1. *)
Definition subgraph_core_section_original_slice (B : set X) : Prop :=
  measure_almost_everywhere Leb [set y : Y | exists hSl : repX (Ss y),
    forall A : set X, gammaX (Ss y) hSl A = H (A `&` mapping_fibre h B y)].

(** Source for [subgraph_core_section_original_slice_transfer]:
    replacing the Hausdorff carrier in the proof of Federer 4.5.9
    (14), p. 493, on an exceptional Hausdorff-null set preserves
    the literal height-slice variation on each ambient set. *)
Lemma subgraph_core_section_original_slice_transfer (B D : set X) :
  @hausdorff_measure R X n ((B `\` D) `|` (D `\` B)) = 0%E ->
  subgraph_core_section_original_slice B ->
  subgraph_core_section_original_slice D.
Proof.
move=> hNull hSlice.
have hEq := @subgraph_core_section_null_carrier R d B D hNull.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hEq hSlice)) => y [hy [hSl eSl]].
exists hSl => A; by rewrite (eSl A) (hy A).
Qed.

(** Source for [subgraph_core_section_integral_of_slice]: the Borel
    indicator calculation of Federer 4.5.9 (14), p. 493, given the
    ambient height-fibre variation. Parts (12) and (13) supply the
    literal current and integral identities. *)
Lemma subgraph_core_section_integral_of_slice (hB : rep (bd T)) (W : set EZ) :
  subgraph_core_section_original_slice (subgraph_current_core f) ->
  borel_set W ->
  is_measure_integral (@lebesgue_scalar_measure R) (partial_function_total
    (fun s : R => @hausdorff_measure R Z d (W `&` [set x : Z |
       (subgraph_current_lower f x <= s%:E)%E /\
       (s%:E <= subgraph_current_upper f x)%E]))) (gamma (bd T) hB W).
Proof.
move=> hSlice hW.
apply: subgraph_height_integral_coordinate.
pose Q (y : Y) := bd (level (y ord0)).
have hAE := measure_almost_everywhere_and hLeb
  (@subgraph_height_level_boundary_representable R h2 d f T hHyp)
  (@subgraph_boundary_height_slice_level_almost R h2 d f T hHyp).
have hI := @subgraph_projected_slice_variation R h2 d f T hHyp Q hB W hW hAE.
apply: (measure_integral_almost_equal hLeb hI).
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hAE hSlice)) => y [[hQ eSl] [hSl hVar]].
change (rep (Q y)) in hQ.
change (Ss y = - embed (y ord0) (Q y)) in eSl.
pose P := embed (y ord0) (Q y).
have hP := @subgraph_height_embed_representable R h2 n d (y ord0) (Q y) hQ.
have hE : Ss y = (-1) *: P by rewrite scaleN1r.
have hNeg : repX ((-1) *: P) by rewrite -hE.
have eVar : gammaX ((-1) *: P) hNeg = gammaX P hP.
  rewrite !current_open_ambient_variation_actual.
  by rewrite (@slice_variation_opp R h2 N d setT hU P hP hNeg).
have eVarSl : gammaX (Ss y) hSl = gammaX P hP.
  transitivity (gammaX ((-1) *: P) hNeg); last exact: eVar.
  rewrite !current_open_ambient_variation_actual.
  by rewrite (@current_variation_current_congruence R h2 N d setT hU
    (Ss y) ((-1) *: P) hSl hNeg hE).
have eProjected := congr1 (fun mu => mu W)
  (@subgraph_height_embed_projected_variation R h2 n d (y ord0) (Q y) hQ).
rewrite /measure_pushforward (Prop_irrelevance
  (@subgraph_height_embed_representable R h2 n d (y ord0) (Q y) hQ) hP)
  in eProjected.
change (gammaX P hP (p @^-1` W) = gamma (Q y) hQ W) in eProjected.
rewrite -eVarSl hVar (@subgraph_core_section_fibre_measure R d f W y)
  in eProjected.
exists (subgraph_level_variation (Q y) W); split; first by [].
change (@hausdorff_measure R Z d (W `&` [set x : Z |
  (subgraph_current_lower f x <= (y ord0)%:E)%E /\
  ((y ord0)%:E <= subgraph_current_upper f x)%E]) =
  subgraph_level_variation (Q y) W).
by rewrite subgraph_level_variation_represented eProjected.
Qed.

End SubgraphCoreSectionIntegral.
