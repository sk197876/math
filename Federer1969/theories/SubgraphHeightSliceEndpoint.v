(** Federer (1969), 4.5.9 (12), p. 489. For almost every scalar
    height the actual support-proper projected slice is the
    negative of the locally rectifiable superlevel boundary. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm EuclideanOneCoordinate
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentRepresentableLinear CurrentProperSupport
  CurrentPushforwardUP CurrentPushforwardSealed
  CurrentPushforwardVariation IntegralCurrentClassesUP
  IntegralCurrentLocalClasses TopologicalGroupUP SubgraphHeightSliceGeometry
  MeasureUP MeasureAlmostUP MeasureAlmostBasic EuclideanLebesgueDimensions
  LebesgueScalarMeasure ScalarEuclideanApproximateLimits
  NormalTopSlab NormalTopSlabForm NormalTopStatement NormalTopCoefficient
  OpenEuclideanCharacteristicCurrent
  SubgraphCurrentStatement
  SubgraphHeightEmbedPushforward SubgraphHeightEmbedAlgebra
  SubgraphHeightLevelPushforward SubgraphHeightLevelRectifiable
  SubgraphHeightSliceCurrent SubgraphHeightSliceRepresentable
  SubgraphHeightBoundarySlice.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphHeightSliceEndpoint.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation N := (n + 1)%N.
Local Notation Z := (R_n R n).
Local Notation Y := (R_n R 1).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation CB m := (@current_space R h2 n setT hV m).
Local Notation C := (@current_space R h2 N setT hU d).
Local Notation p := (@normal_top_projection R n).
Local Notation pImage := (@subgraph_height_projection_image R n).
Local Notation pSmooth := (@subgraph_height_projection_smooth R n).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation repS := (@is_integration_representable_current R h2 N d setT hU).
Local Notation repB := (@is_integration_representable_current R h2 n d setT hV).
Local Notation rectB := (@is_locally_rectifiable_current R h2 n setT hV d).
Local Notation proper W :=
  (@is_current_proper_on_support R h2 N n d setT hU setT W p pImage).
Local Notation project W hW := (@CurrentPushforward.value R h2 N n d
  setT setT hU hV W p pImage pSmooth hW).
Local Notation push s := (@subgraph_height_embed_pushforward R h2 n d s).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R 1).

Variable f : Z -> R.
Variable T : CB n.
Hypothesis hHyp : @subgraph_current_hypotheses R h2 n T f.
Local Notation hf := (let: And3 hF _ _ := hHyp in hF).
Local Notation E s := (@subgraph_height_level_current R h2 n f hf s).
Local Notation S := (@subgraph_boundary_height_current R h2 d f).
Local Notation hS := (@subgraph_boundary_height_flat R h2 d f T hHyp).
Local Notation Ss := (@subgraph_boundary_height_slice R h2 d f T hHyp).

(** Source for [subgraph_boundary_height_slice_representable]:
    the local normality of the actual subgraph boundary gives
    representable height slices by the compact slice theorem,
    as used in Federer 4.5.9(12) and (13), p. 489. *)
Lemma subgraph_boundary_height_slice_representable :
  measure_almost_everywhere Leb [set y : Y | repS (Ss y)].
Proof.
exact: (@subgraph_local_height_slice_representable R h2 n d S hS
  (@subgraph_boundary_height_normal R h2 d f T hHyp)).
Qed.

(** Source for [subgraph_height_project_negative_embedding]:
    p is proper on the actual negative height-image current, and
    its pushforward recovers the negative base current because
    p composed with Delta_s is the identity in Federer 4.5.9(12). *)
Local Lemma subgraph_height_project_negative_embedding s (B : CB d) (W : C) :
  W = - push s B -> exists hW : proper W, project W hW = - B.
Proof.
move=> ->.
rewrite -subgraph_height_embed_opp.
exists (@subgraph_height_projection_proper R h2 n d s (- B)).
exact: subgraph_height_embed_projected_current.
Qed.

(** Source for [subgraph_height_level_boundary_representable]:
    the actual superlevel boundary in Federer 4.5.9(12), p. 489,
    is representable for almost every height, by support-proper
    pushforward of the locally represented ambient slices. *)
Lemma subgraph_height_level_boundary_representable :
  measure_almost_everywhere Leb [set y : Y | repB (bd (E (y ord0)))].
Proof.
have hStrong := @subgraph_boundary_height_slice_level_almost R h2 d f T hHyp.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb
    subgraph_boundary_height_slice_representable hStrong))=> y [hy hz].
have [hW e] := subgraph_height_project_negative_embedding hz.
have hRep := @current_pushforward_representable R h2 N n d setT setT
  hU hV (Ss y) hy p pImage pSmooth hW.
rewrite e in hRep.
have h := @represented_current_difference R h2 n d setT hV
  0 (- bd (E (y ord0))) (@represented_current_zero R h2 n d setT hV) hRep.
by rewrite sub0r opprK in h.
Qed.

(** Source for [federer_4_5_9_12]: "(12) For L^1 almost all s in
    R, p_# <S,Y_{n+1},s> = - boundary[E^n restricted {f >= s}]
    in R_{n-1}^loc(R^n)", Federer 4.5.9, p. 483, proved on p. 489.
    The support-proper witness is retained for the original smooth
    p-image. The current in the equality has degree d = n-1. *)
Theorem federer_4_5_9_12 :
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set s : R |
    (exists hP : proper (Ss (euclidean_one_embed s)),
      project (Ss (euclidean_one_embed s)) hP = - bd (E s)) /\
    rectB (- bd (E s))].
Proof.
have hStrong := @subgraph_boundary_height_slice_level_almost R h2 d f T hHyp.
pose P : set Y := [set y |
  (exists hP : proper (Ss y), project (Ss y) hP = - bd (E (y ord0))) /\
  rectB (- bd (E (y ord0)))].
have hP : measure_almost_everywhere Leb P.
  apply: (measure_almost_everywhere_mono hLeb _
    (measure_almost_everywhere_and hLeb hStrong
      subgraph_height_level_boundary_representable))=> y [hy hz].
  split; first exact: subgraph_height_project_negative_embedding hy.
  apply: (@TopologicalGroupUP.subgroup_inv (CB d) (fun A B => A + B)
    (fun A => - A) 0 rectB (@locally_rectifiable_current_subgroup
      R h2 n d setT hV)).
  pose B := @subgraph_height_superlevel R n f (y ord0).
  pose hB := @subgraph_height_superlevel_measurable R n f (y ord0) hf.
  change (repB (bd (E (y ord0)))) in hz.
  change (rectB (bd (E (y ord0)))).
  have e : E (y ord0) =
      @open_euclidean_characteristic_current R h2 n setT hV B hB by [].
  rewrite e in hz *.
  exact: (@characteristic_boundary_locally_rectifiable R h2 d hV B hB hz).
have e s : euclidean_one_embed s ord0 = s := @euclidean_one_embedK R s.
have ePre : (@euclidean_one_embed R) @^-1` (~` P) =
    ~` [set s : R |
      (exists hP : proper (Ss (euclidean_one_embed s)),
        project (Ss (euclidean_one_embed s)) hP = - bd (E s)) /\
      rectB (- bd (E s))].
  apply: funext=> s; apply: propext.
  by rewrite /P /= e.
move: hP; rewrite /measure_almost_everywhere
  (@euclidean_one_embed_measure_preimage R (~` P)) ePre.
by [].
Qed.
End SubgraphHeightSliceEndpoint.
