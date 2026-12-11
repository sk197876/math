(** Federer (1969), 4.5.9 (12), p. 489. The height slice of
    the signed subgraph boundary is the negative height embedding
    of the boundary of the superlevel characteristic current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm EuclideanOneCoordinate
  CurrentSpaces CurrentDegreeTransport CurrentDegreeTransportIdentity
  CurrentBoundary CurrentBoundaryDegreeTransport CurrentRectifiableSourceUP
  CurrentPushforwardSealed FlatCurrentsUP FlatCurrentUnion
  CurrentLocallyFlatBoundary MapSliceLocalFlat
  MeasureUP MeasureAlmostUP MeasureAlmostBasic EuclideanLebesgueDimensions
  NormalTopSlabForm NormalTopStatement NormalTopCoefficient
  SubgraphCurrentStatement SubgraphCurrentBoundary SubgraphHeightSliceMap
  SubgraphHeightTopLocal SubgraphHeightTopSlice SubgraphHeightLevelPushforward
  SubgraphHeightEmbedPushforward SubgraphHeightEmbedAlgebra
  SubgraphHeightSliceCurrent SubgraphLocalHeightSliceBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphHeightBoundarySlice.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation N := (n + 1)%N.
Local Notation Z := (R_n R n).
Local Notation Y := (R_n R 1).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C m := (@current_space R h2 N setT hU m).
Local Notation CB m := (@current_space R h2 n setT hV m).
Local Notation h := (@subgraph_height_map R n).
Local Notation hLocal := (@subgraph_height_map_local_lipschitz R n).
Local Notation bd m := (@current_boundary R h2 N m setT hU).
Local Notation bdB := (@current_boundary R h2 n d setT hV).
Local Notation tr a b := (@current_degree_transport R h2 N setT hU a b).
Local Notation lflat m := (@is_locally_flat_current R h2 N m setT hU).
Local Notation slice m P hP := (@map_slice_local R h2 N 1 m setT hU
  h hLocal P hP).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R 1).

Variable f : Z -> R.
Variable T : CB n.
Hypothesis hHyp : @subgraph_current_hypotheses R h2 n T f.
Local Notation A := (@subgraph_signed_top R h2 n f).
Local Notation hA := (@subgraph_signed_top_locally_flat R h2 n f).
Local Notation hf := (let: And3 hF _ _ := hHyp in hF).
Local Notation E s := (@subgraph_height_level_current R h2 n f hf s).
Local Notation S := (@subgraph_boundary_height_current R h2 d f).
Local Notation hS := (@subgraph_boundary_height_flat R h2 d f T hHyp).
Local Notation Ss := (@subgraph_boundary_height_slice R h2 d f T hHyp).
Local Notation push k s := (@subgraph_height_embed_pushforward R h2 n k s).

(** Source for [subgraph_height_boundary_degree]: the signed
    subgraph boundary in Federer 4.5.9(12), p. 489, is the boundary
    of the signed top input when both are given the corresponding
    total degrees of the slice in 4.3.1, p. 437. *)
Local Lemma subgraph_height_boundary_degree :
  bd (d + 1)%N A = S.
Proof.
have e := @current_boundary_degree_transport R h2 N setT hU
  (d + 1)%N n (addn1 d) A.
have hDegree : (congr1 (fun k : nat => k.+1) (addn1 d)) = addn1 n :=
  Prop_irrelevance _ _.
rewrite hDegree subgraph_signed_top_boundary in e.
have e' := congr1 (tr n (d + 1)%N (esym (addn1 d))) e.
rewrite current_degree_transport_roundtrip in e'.
exact: e'.
Qed.

(** Source for [subgraph_boundary_height_slice_congruence]: the
    local 4.3.1 height slice depends on the current alone under
    the equal-degree identification in Federer 4.5.9(12), p. 489. *)
Local Lemma subgraph_boundary_height_slice_congruence (P Q : C (d + 1))
    (hP : lflat (d + 1) P) (hQ : lflat (d + 1) Q) (y : Y) :
  P = Q -> slice d P hP y = slice d Q hQ y.
Proof.
move=> e; case: Q / e in hQ *.
by rewrite (Prop_irrelevance hP hQ).
Qed.

(** Source for [subgraph_signed_top_height_slice_level_almost]: the
    first displayed identity of the proof of Federer 4.5.9(12),
    p. 489, as equality of the actual canonical height slice
    and the smooth image of the base characteristic current. *)
Lemma subgraph_signed_top_height_slice_level_almost :
  measure_almost_everywhere Leb
    [set y : Y | slice n A hA y = push n (y ord0) (E (y ord0))].
Proof.
have hTop := @subgraph_signed_top_height_slice R h2 n f.
apply: (measure_almost_everywhere_mono hLeb _ hTop)=> y hy.
exact: (@current_rectifiable_source_unique R h2 N n setT hU
  (@subgraph_height_fibre_field R n f (y ord0)) _ _ hy
  (@subgraph_height_level_pushforward_source R h2 n f hf (y ord0))).
Qed.

(** Source for [subgraph_boundary_height_slice_level_almost]:
    strengthening of the displayed formula of Federer 4.5.9(12),
    p. 489, by retaining the whole ambient slice before its
    projection. The proof uses the boundary identity of the
    4.3.1 slice and the smooth embedding's boundary law. *)
Lemma subgraph_boundary_height_slice_level_almost :
  measure_almost_everywhere Leb
    [set y : Y | Ss y = - push d (y ord0) (bdB (E (y ord0)))].
Proof.
have hAnti := @subgraph_local_height_slice_boundary_almost R h2 N
  setT hU h hLocal d A hA.
have hTop := subgraph_signed_top_height_slice_level_almost.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hAnti hTop))=> y [hy hz].
pose hBd := @locally_flat_current_boundary R h2 N (d + 1) setT hU A hA.
change (bd d (slice n A hA y) =
  - slice d (bd (d + 1)%N A) hBd y) in hy.
change (slice n A hA y = push n (y ord0) (E (y ord0))) in hz.
have hEq := @subgraph_boundary_height_slice_congruence (bd (d + 1)%N A)
  S hBd hS y subgraph_height_boundary_degree.
rewrite hz hEq subgraph_height_embed_boundary in hy.
change (slice d S hS y = - push d (y ord0) (bdB (E (y ord0)))).
by rewrite hy opprK.
Qed.

End SubgraphHeightBoundarySlice.
