(** Federer (1969), 4.5.9 (14), p. 493. Heights in the core are
    projected by a literal isometry to the base section. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanHausdorffLebesgue LipschitzUP
  HausdorffMeasure HausdorffIsometricEmbedding MappingMultiplicity
  RectifiableCoareaRemainders MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureFiniteClosure MeasureNullModification
  EuclideanLebesgueDimensions NormalTopSlab SubgraphCurrentHead
  SubgraphHeightSliceMap SubgraphHeightSliceGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreSectionGeometry.
Variable R : realType.
Variable d : nat.
Local Notation n := d.+1.
Local Notation N := (n + 1)%N.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R 1)).
Local Notation p := (@normal_top_projection R n).
Local Notation height := (@normal_top_height R n).
Local Notation h := (@subgraph_height_map R n).
Local Notation q := (@subgraph_height_embed R n).
Local Notation H := (@hausdorff_measure R X d).

(** Source for [subgraph_core_section_fibre_measure]: the isometric
    identification of the very last two integrals of Federer
    4.5.9 (14), p. 493. The weight is a base set indicator. *)
Lemma subgraph_core_section_fibre_measure (f : Z -> R) (W : set Z) (y : Y) :
  H ((p @^-1` W) `&` mapping_fibre h (subgraph_current_core f) y) =
  @hausdorff_measure R Z d (W `&` [set x : Z |
    (subgraph_current_lower f x <= (y ord0)%:E)%E /\
    ((y ord0)%:E <= subgraph_current_upper f x)%E]).
Proof.
pose s := y ord0.
have ey : @euclidean_one_embed R s = y.
  apply/ffunP => i; rewrite (ord1 i) /euclidean_one_embed ffunE.
  by [].
pose A : set Z := W `&` [set x : Z |
  (subgraph_current_lower f x <= s%:E)%E /\
  (s%:E <= subgraph_current_upper f x)%E].
have eImage : q s @` A =
    (p @^-1` W) `&` mapping_fibre h (subgraph_current_core f) y.
  apply/seteqP; split.
  - move=> z [x [hx [hL hU]] <-].
    split; first by change (W (p (q s x))); rewrite
      subgraph_height_embed_projection.
    split.
    + change ((subgraph_current_lower f (p (q s x)) <=
        (height (q s x))%:E)%E /\ ((height (q s x))%:E <=
        subgraph_current_upper f (p (q s x)))%E).
      by rewrite subgraph_height_embed_projection subgraph_height_embed_height.
    rewrite -ey; apply: (@subgraph_height_map_level R n (q s x) s).2.
    exact: subgraph_height_embed_height.
  - move=> z [hz [hC hzY]].
    have hzS : height z = s.
      apply: (@subgraph_height_map_level R n z s).1.
      exact: eq_trans hzY (esym ey).
    exists (p z); last exact: subgraph_height_embed_inverse hzS.
    split; first exact: hz.
    change ((subgraph_current_lower f (p z) <= (height z)%:E)%E /\
      ((height z)%:E <= subgraph_current_upper f (p z))%E) in hC.
    by rewrite hzS in hC.
rewrite -eImage.
exact: (@hausdorff_isometric_embedding_invariance R Z X (q s) p
  (subgraph_height_embed_projection s) (subgraph_height_embed_isometry s) d A).
Qed.

(** Source for [subgraph_core_section_height_lipschitz]: the height
    in 4.5.9 (14), p. 493, is globally Lipschitz for the original
    inner metrics of Hausdorff measure, by 3.1.1, p. 209. *)
Lemma subgraph_core_section_height_lipschitz :
  @is_metric_lipschitz R X Y setT h.
Proof.
have [M [hM hB]] := @subgraph_height_map_bounded R n.
have hM1 : 0 < M + 1 := ltr_wpDl hM ltr01.
exists (M + 1); split; first exact: hM1.
split; first exact: ltW hM1.
move=> x y _ _.
rewrite !inner_metric_distanceE -linearB.
apply: le_trans (hB _) _; apply: ler_wpM2r.
- exact: (real_seminorm_nonnegative
    (inner_norm_real_norm (@euclidean_inner_productP R N)).1 _).
by rewrite lerDl ler01.
Qed.

(** Source for [subgraph_core_section_null_carrier]: the exceptional
    part of (5) has null fibres in the calculation of 4.5.9 (14),
    p. 493. Federer 2.10.25, pp. 189–190, gives a single conull set
    of heights for every ambient test set. *)
Lemma subgraph_core_section_null_carrier (B C : set X) :
  @hausdorff_measure R X n ((B `\` C) `|` (C `\` B)) = 0%E ->
  measure_almost_everywhere (@euclidean_lebesgue_measure R 1)
    [set y : Y | forall A : set X,
      H (A `&` mapping_fibre h B y) = H (A `&` mapping_fibre h C y)].
Proof.
move=> hNull.
pose E := (B `\` C) `|` (C `\` B).
have hF := @rectifiable_coarea_null_source_remainder R N 1 n 1 h E
  (ltn0Sn d) subgraph_core_section_height_lipschitz hNull.
have eDegree : (n - 1 = d)%N by rewrite subn1.
have eMeasure : @hausdorff_measure R Y 1 = @euclidean_lebesgue_measure R 1.
  apply: funext => D; exact: (@euclidean_hausdorff_spherical_lebesgue R 1 D).1.
rewrite eDegree eMeasure in hF.
apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R 1)
  _ hF) => y hFy A.
apply: (@measure_null_modification_value R X H
  (@hausdorff_measure_is_measure R X d) _ _ (mapping_fibre h E y) hFy).
move=> x hn; split=> [[hx [hb hy]] | [hx [hc hy]]]; split=> //;
  split=> //; apply: contrapT => hnC; apply: hn; split=> //.
- left; by split.
right; by split.
Qed.

End SubgraphCoreSectionGeometry.
