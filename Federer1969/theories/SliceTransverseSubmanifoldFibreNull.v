(** Federer (1969), 4.3.11, pp. 448–449: the transverse equal-level
    part of each boundary submanifold is null in the slice dimension.
    The coordinate derivative has range equal to the submanifold
    tangent by 3.1.22, pp. 235–236. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormBoundedLinearTopology
  NormRegularity NormClassOneUP NormClassOneRestriction NormClassOneComposition
  RankThresholdOpen LinearRankUP LinearRankAtLeast LinearSurjectiveRank
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness
  FiniteCoordinates TangentConeUP EuclideanSubmanifoldUP NormCoordinateSystemUP
  SubmanifoldCoordinateSystems SubmanifoldCoordinateDifferential ClassOneDomainNullImage
  HausdorffMeasure MeasureUP MeasureBasic MeasureAlmostBasic EuclideanNormCountableBase
  CountableBaseLindelof SliceTransverseRegularFibreNull.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section BoundaryFibreNull.
Variable R : realType.
Variables N n k : nat.
Local Notation E d := (R_n R d).
Local Notation Nrm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation I d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation X := (E N).
Local Notation XN := (real_norm_metric_space (hN N)).
Local Notation Y := (E n).
Local Notation P := (E (n+k)).
Variables (A L B : set X) (f : X -> Y) (D : X -> Hom X Y) (z : Y).
Hypotheses (hL : @is_euclidean_submanifold R N (n+k) 1%N L)
  (hD : is_norm_class_one_field (Nrm N) (Nrm n) A f D).
Hypothesis hB : B `<=` (L `&` (A `&` [set x | f x = z])).
Hypothesis hRank : forall x, B x -> forall y : Y,
  exists v, norm_tangent_cone (Nrm N) L x v /\ D x v = y.

(** Source for [slice_transverse_submanifold_fibre_null]: the graph
    reduction of Federer 4.3.11, p. 449, on each boundary stratum.
    Countable charts suffice for nullity by 2.1.2, pp. 53–54. *)
Theorem slice_transverse_submanifold_fibre_null q : (k < q)%N ->
  @hausdorff_measure R (I N) q B = 0%E.
Proof.
move=> hkq.
pose H := @hausdorff_measure R (I N) q.
pose hH := @hausdorff_measure_is_measure R (I N) q.
pose Cover := [set T : set XN | open T /\ H (B `&` T)=0%E].
have hLocal : B `<=` \bigcup_(T in Cover) T.
  move=> b hb.
  have [T [V [phi [psi [hbT hc]]]]] := @submanifold_coordinate_system_exists R N (n+k) 1%N L
    hL b (@hB b hb).1.
  have [J [hJ [_ hTan]]] := @submanifold_coordinate_inverse_differential R N (n+k)
    L T V phi psi hc.
  pose V0 := [set u : P | V u /\ A (psi u)].
  pose g u := f (psi u).
  pose DG u := hom_comp (D (psi u)) (J u).
  have hField : is_norm_class_one_field (Nrm (n+k)) (Nrm n) V0 g DG :=
    @norm_class_one_composite_field R P X Y (Nrm (n+k)) (Nrm N) (Nrm n)
      (hN (n+k)) (hN N) (hN n) V A psi f J D hJ hD.
  have hFullRank u : V0 u -> B (psi u) -> has_linear_rank (DG u) n.
    move=> hu hBu.
    apply: (@linear_rank_from_full_threshold R P Y n (@coordinate_basis R n)
      (@coordinate_basisP R n)).
    apply: (@linear_surjective_rank_at_least R P Y n (@coordinate_basis R n)
      (@coordinate_basisP R n))=> y.
    have [v [hv e]] := @hRank (psi u) hBu y.
    rewrite (@hTan u hu.1) in hv.
    have [w _ hw] := hv.
    by exists w; rewrite /DG hom_compE hw.
  pose W := [set u : P | V0 u /\ linear_rank_at_least (DG u) n].
  have hV0 u : V0 u -> norm_domain_interior (Nrm (n+k)) V0 u.
    by move=> hu; exact: (norm_class_one_zero hField hu).1.
  have hW u : W u -> norm_domain_interior (Nrm (n+k)) W u.
    move=> [hu hUrank].
    change (norm_domain_interior (Nrm (n+k)) (fun v=>V0 v /\ linear_rank_at_least (DG v) n) u).
    exact (@rank_threshold_interior R P Y (Nrm (n+k)) (@euclidean_inner_product R (n+k))
      (@euclidean_inner_product R n) (@euclidean_inner_productP R (n+k))
      (@euclidean_inner_productP R n) (n+k) (@coordinate_basis R (n+k))
      (@coordinate_basisP R (n+k)) erefl V0 DG hV0 (norm_class_one_continuity hField)
      u n hu hUrank).
  have hWV : W `<=` V0 by move=> u [].
  have hDW := @norm_class_one_field_open_restriction R P Y (Nrm (n+k)) (Nrm n)
    V0 W g DG hWV hW hField.
  have hgW : norm_class (hN (n+k)) (hN n) W g 1%N :=
    (@norm_class_firstP R P Y (Nrm (n+k)) (Nrm n) (hN (n+k)) (hN n) W g).2
      (ex_intro _ DG hDW).
  have hWRank u : (W `&` [set x | g x = z]) u -> has_linear_rank (DG u) n.
    move=> hu; apply: (@linear_rank_from_full_threshold R P Y n (@coordinate_basis R n)
      (@coordinate_basisP R n)); exact: hu.1.2.
  pose S := W `&` [set u | g u = z].
  have hS : @hausdorff_measure R (I (n+k)) q S = 0%E :=
    @slice_transverse_regular_fibre_null R n k W g DG z hgW hDW hWRank q hkq.
  have hSV : S `<=` V by move=> u hu; exact: hu.1.1.1.
  have hImage : H (psi @` S) = 0%E.
    apply: (@class_one_domain_hausdorff_null_image R (n+k) N q V S psi _ hSV hS).
    by exists J.
  have hBT : (B `&` T) `<=` (psi @` S).
    move=> x [hx hxT].
    have hBack : (psi @` V) x by rewrite (norm_coordinate_image hc); exact: (conj (@hB x hx).1 hxT).
    have [u hu hux] := hBack.
    have huB : B (psi u) by rewrite hux.
    have huV0 : V0 u := conj hu (@hB (psi u) huB).2.1.
    have hR := @hFullRank u huV0 huB.
    exists u; last exact: hux.
    split; last exact: (@hB (psi u) huB).2.2.
    split; first exact: huV0.
    exact: (linear_rank_at_leastP n hR).2 (leqnn n).
  have hT : @open XN T.
    rewrite openE=> x hx.
    exact: (@norm_domain_interior_neighbourhood R X (Nrm N) (hN N) T x).1
      (norm_class_continuous (norm_coordinate_class_forward hc) hx).1.
  exists T=> //; split; first exact: hT.
  exact: (@measure_null_subset R X H hH _ _ hBT hImage).
have [Base hBase] := @euclidean_norm_countable_open_base R N.
have [G [hG [hCount hCover]]] := @countable_base_open_subcover XN Base B Cover
  hBase (fun T hT => hT.1) hLocal.
have hUnion := @measure_null_countable_union R X [the choiceType of set X] H hH G
  (fun T => B `&` T) hCount (fun T hT => (hG T hT).2).
apply: (@measure_null_subset R X H hH _ _ _ hUnion)=> x hx.
have [T hT hxT] := @hCover x hx.
by exists T=> //; split.
Qed.
End BoundaryFibreNull.
