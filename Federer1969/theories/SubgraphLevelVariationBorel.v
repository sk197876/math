(** Federer (1969), 4.5.9 (13), p. 489. The actual mass of
    the height slices is transported to the base by the inverse
    of the affine isometric embedding. The resulting identity is
    stated on every Borel set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentDomain CurrentSpaces CurrentBoundary CurrentContraction
  CurrentIntegrationCriterion CurrentRepresentableLinear CurrentDegreeTransport
  CurrentOpenAmbientVariationSealed NormalTopSlabForm NormalTopCoefficient
  NormalTopSlab NormalTopForms NormalTopStatement NormalTopBoundaryValue
  NormalTopPullbackField NormalTopIntegrable EuclideanLebesgueDimensions
  MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralAlmostEquality PartialFunctionBasic TopologicalBorel
  ContinuousBorelPreimages SlicePropertiesRestriction
  SubgraphCurrentStatement SubgraphCurrentBoundary SubgraphProjectedRadon
  SubgraphVerticalVariationEquality SubgraphHeightEmbedPushforward
  SubgraphHeightVariationTransport SubgraphHeightSliceCurrent
  SubgraphHeightSliceVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphLevelVariationBorel.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation N := (n + 1)%N.
Local Notation Z := (R_n R n).
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation YT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R 1))).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R N setT).
Local Notation CX m := (@current_space R h2 N setT hU m).
Local Notation CB m := (@current_space R h2 n setT hV m).
Local Notation repX := (@is_integration_representable_current R h2 N d setT hU).
Local Notation repB := (@is_integration_representable_current R h2 n d setT hV).
Local Notation varX := (@normal_top_variation R h2 n d).
Local Notation image := (@normal_top_image R n).
Local Notation varB Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV Q hQ).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation V f := (@normal_top_last_current R h2 d (S f)).
Local Notation pU :=
  (fun x : UT => (@normal_top_projection R n (set_val x) : EZ)).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation embed s := (@subgraph_height_embed_pushforward R h2 n d s).
Local Notation hyp f T := (@subgraph_current_hypotheses R h2 n T f).

(** Source for [subgraph_level_variation]: the variation of the
    actual level boundary in Federer 4.5.9 (13), p. 489. Select zero
    on the exceptional heights where it has no representation, in
    the same sense as the slice integral of 4.3.2(2), p. 439. *)
Definition subgraph_level_variation (Q : CB d) : set EZ -> \bar R :=
  if pselect (repB Q) is left hQ then varB Q hQ else fun _ => 0%E.

(** Source for [subgraph_level_variation_represented]: the selected
    variation in Federer 4.5.9 (13), p. 489, agrees with the original
    variation of 4.1.7 wherever that representation exists. *)
Lemma subgraph_level_variation_represented (Q : CB d) (hQ : repB Q) :
  subgraph_level_variation Q = varB Q hQ.
Proof.
rewrite /subgraph_level_variation; case: pselect => [hQ' | /(_ hQ)//].
by rewrite (Prop_irrelevance hQ' hQ).
Qed.

(** Source for [subgraph_height_negate_represented]: the sign in
    Federer 4.5.9 (12), p. 489, preserves representability by 4.1.7. *)
Local Lemma subgraph_height_negate_represented (P : CX d) :
  repX P -> repX (- P).
Proof.
move=> hP.
have hNeg := @represented_current_difference R h2 N d setT hU 0 P
  (@represented_current_zero R h2 N d setT hU) hP.
by rewrite sub0r in hNeg.
Qed.

(** Source for [subgraph_height_negate_variation]: the sign in
    Federer 4.5.9 (12), p. 489, preserves the mass in every set, by
    the normalized representation of 4.1.7, p. 358. *)
Local Lemma subgraph_height_negate_variation (P : CX d) (hP : repX P) :
  varX (- P) = varX P.
Proof.
have hNeg : repX ((-1) *: P) by rewrite scaleN1r;
  exact: subgraph_height_negate_represented hP.
have e : varX ((-1) *: P) = varX P.
  rewrite (normal_top_variation_represented hNeg)
    (normal_top_variation_represented hP).
  exact: (@slice_variation_opp R h2 N d setT hU P hP hNeg).
by rewrite scaleN1r in e.
Qed.

(** Source for [subgraph_projected_slice_variation]: the projected
    form of the variation identity in Federer 4.5.9 (13), p. 489.
    Parts (10) and (12) identify the two sides of the ambient slice
    variation integral with the base boundary and its level family. *)
Theorem subgraph_projected_slice_variation (f : Z -> R) (T : CB n)
    (hHyp : hyp f T) (Q : YT -> CB d) (hB : repB (bd T)) (A : set EZ) :
  borel_set A ->
  measure_almost_everywhere Leb [set y : YT | repB (Q y) /\
    @subgraph_boundary_height_slice R h2 d f T hHyp y =
      - embed (y ord0) (Q y)] ->
  is_measure_integral Leb (partial_function_total
    (fun y : YT => subgraph_level_variation (Q y) A)) (varB (bd T) hB A).
Proof.
move=> hA hQ.
pose P := @subgraph_boundary_height_current R h2 d f.
pose hP := @subgraph_boundary_height_flat R h2 d f T hHyp.
pose sl := @subgraph_boundary_height_slice R h2 d f T hHyp.
have [hB' [hV eV]] := @federer_4_5_9_10_vertical R h2 d f T hHyp.
have eRound := @subgraph_boundary_height_current_roundtrip R h2 d f.
have eRad := @subgraph_normal_top_variation_image_ambient R h2 n d
  (V f) hV.
rewrite eV (Prop_irrelevance hB' hB) in eRad.
have hNorm := @subgraph_boundary_height_normal R h2 d f T hHyp.
have hProj : continuous pU := @normal_top_lower_continuous R n.
have hBorel := @continuous_borel_preimage UT EZ pU hProj A hA.
pose hm := euclidean_lebesgue_is_measure R 1.
have hSl : measure_almost_everywhere Leb [set y : YT | repX (sl y)].
  apply: (measure_almost_everywhere_mono hm _ hQ) => y [hRep e].
  change (repX (sl y)).
  rewrite /sl e; apply: subgraph_height_negate_represented.
  exact: (@subgraph_height_embed_representable R h2 n d (y ord0) (Q y) hRep).
have hRate : repX (@current_contraction R h2 N 1 d setT hU
    (@normal_top_last_form R h2 n)
    (@current_degree_transport R h2 N setT hU (d + 1) (1 + d)
      (addnC d 1) P)).
  by rewrite /P eRound; exact: hV.
have hI := @subgraph_height_slice_variation R h2 n d P hP (pU @^-1` A)
  hNorm hRate hBorel hSl.
rewrite /P eRound in hI.
change (is_measure_integral Leb (partial_function_total
  (fun y : YT => image (varX (sl y)) A)) (image (varX (V f)) A)) in hI.
rewrite eRad in hI.
apply: (measure_integral_almost_equal hm hI).
apply: (measure_almost_everywhere_mono hm _ hQ) => y [hRep e].
exists (subgraph_level_variation (Q y) A); split; last by [].
change (image (varX (sl y)) A = subgraph_level_variation (Q y) A).
pose hE := @subgraph_height_embed_representable R h2 n d (y ord0) (Q y) hRep.
rewrite /sl e (subgraph_height_negate_variation hE)
  (subgraph_level_variation_represented hRep).
rewrite (@subgraph_normal_top_variation_image_ambient R h2 n d _ hE).
exact: (congr1 (fun mu => mu A)
  (@subgraph_height_embed_projected_variation R h2 n d (y ord0) (Q y) hRep)).
Qed.

End SubgraphLevelVariationBorel.
