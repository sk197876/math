(** Federer (1969), 4.5.9 (13), p. 489. The slice variation
    formula of 4.3.2(2) for compact cutoffs implies its local
    counterpart by an exhaustion with closed Euclidean balls. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentDomain CurrentSpaces CurrentDegreeTransport CurrentIntegrationCriterion
  NormalCurrentsUP CurrentContraction CurrentScalarCutoffs
  EuclideanLebesgueDimensions EuclideanNormClosedBalls MetricClosedBalls
  MeasureUP MeasureAlmostUP MeasureIntegralUP PartialFunctionBasic
  ExtendedRealOrderTopology TopologicalBorel BorelFamilyBasic
  ContinuousBorelPreimages
  IsotropyGroupTopology
  AlternatingZero FlatCurrentsUP SmoothCompactSet MapSliceLocalFlat
  MapSliceDensityMeasure NormalTopSlabForm NormalTopForms NormalTopStatement
  SubgraphHeightSliceMap SubgraphLocalHeightSliceVariation
  SubgraphSliceVariationExhaustion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphHeightSliceVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R 1))).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R N setT).
Local Notation C m := (@current_space R h2 N setT hU m).
Local Notation rep m :=
  (@is_integration_representable_current R h2 N m setT hU).
Local Notation var m := (@normal_top_variation R h2 n m).
Local Notation h := (@subgraph_height_map R n).
Local Notation hLocal := (@subgraph_height_map_local_lipschitz R n).
Local Notation lflat m := (@is_locally_flat_current R h2 N m setT hU).
Local Notation local_slice P hP := (@map_slice_local R h2 N 1 k setT hU
  h hLocal P hP).
Local Notation alpha := (@normal_top_last_form R h2 n).
Local Notation vertical P := (@current_contraction R h2 N 1 k setT hU alpha
  (@current_degree_transport R h2 N setT hU (k + 1) (1 + k) (addnC k 1) P)).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).

(** Source for [subgraph_height_variation_borel]: every Borel set
    is measurable for the represented variation in Federer 4.1.7,
    p. 357, as used in the slice variation integral of 4.5.9 (13). *)
Local Lemma subgraph_height_variation_borel (P : C k) (A : set UT) :
  borel_set A -> measure_measurable (var k P) A.
Proof.
move=> hA; case: (pselect (rep k P)) => [hP | hNo].
  rewrite (normal_top_variation_represented hP).
  exact: (@map_slice_variation_borel_measurable R h2 N setT hU k P hP A hA).
rewrite /normal_top_variation; case: pselect => [/hNo // | _].
by move=> B; rewrite adde0.
Qed.

(** Source for [subgraph_height_slice_variation]: the ambient
    form of the variation identity in Federer 4.5.9 (13), p. 489.
    Integrating the actual locally defined slice variations over
    any Borel set gives the variation of the vertical contraction. *)
Theorem subgraph_height_slice_variation (P : C (k + 1)) (hP : lflat (k + 1) P)
    (A : set UT) :
  @is_locally_normal_current R h2 N setT hU (k + 1) P ->
  rep k (vertical P) -> borel_set A ->
  measure_almost_everywhere Leb [set y : YT | rep k (local_slice P hP y)] ->
  is_measure_integral Leb (partial_function_total
    (fun y : YT => var k (local_slice P hP y) A)) (var k (vertical P) A).
Proof.
move=> hNP hQ hA hRepAE.
pose B j := metric_closed_ball (0 : XT) j.+1%:R.
pose v := (fun x : UT => (set_val x : XT)).
pose F j := A `&` (v @^-1` B j).
have hF j : borel_set (F j).
  have hB := @continuous_borel_preimage UT XT v
    (@set_type_val_continuous XT setT) (B j)
    (closed_borel_set (@metric_closed_ball_closed R XT (0 : XT) j.+1%:R)).
  exact: (borel_family_binary_intersection (borel_sets_family UT) hA hB).
have hMono j l : (j <= l)%N -> F j `<=` F l.
  move=> hjl x [hx hB]; split=> //.
  apply: le_trans hB _.
  by rewrite ler_nat ltnS.
have hUnion : (\bigcup_j F j) = A.
  apply/seteqP; split; first by move=> x [j _ [hx _]].
  move=> x hx.
  have hD : 0 <= NX (v x) by exact: inner_norm_nonnegative.
  pose j := Num.bound (NX (v x)).
  exists j => //; split=> //.
  change (B j (v x)).
  rewrite /B euclidean_norm_closed_ballE.
  change (NX (v x - 0) <= j.+1%:R).
  rewrite subr0.
  apply: ltW; apply: lt_le_trans (archi_boundP hD) _.
  by rewrite ler_nat.
rewrite -hUnion.
apply: (@subgraph_slice_variation_exhaustion R UT YT Leb
  (euclidean_lebesgue_is_measure R 1) (var k (vertical P))
  (subgraph_local_slice_variation_measure (vertical P))
  (fun y => var k (local_slice P hP y))
  (fun y => subgraph_local_slice_variation_measure (local_slice P hP y)) F).
- move=> j; exact: subgraph_height_variation_borel (hF j).
- move=> y j; exact: subgraph_height_variation_borel (hF j).
- exact: hMono.
move=> j.
pose K := @Build_smooth_compact_set R X NX hNX setT (B j) (subsetT (B j))
  (@euclidean_norm_closed_ball_compact R N (0 : XT) j.+1%:R).
have [beta [W [_ [hKW [_ hOne]]]]] := @current_compact_scalar_cutoff R h2
  N setT hU K.
apply: (@subgraph_height_slice_variation_on_plateau R h2 n k P hP beta
  (F j) hNP hQ (hF j) _ hRepAE).
move=> x [_ hx].
by rewrite (hOne _ (hKW _ hx)) zero_formK.
Qed.

End SubgraphHeightSliceVariation.
