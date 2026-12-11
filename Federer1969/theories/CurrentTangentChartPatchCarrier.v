(** Federer (1969), 4.3.17(1), p. 457. The relatively open
    image of a compact polyhedral region's interior is a
    finite manifold patch. The omitted image is H^m-null. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormBoundedLinearTopology InnerNorm
  InnerMetric HilbertFormCompactness InnerNormTopologyAdapters
  EuclideanDistributionMeasureContext TopDifferentialJetFamily
  MetricClosedBalls CoveringFamilyUP CoveringFamilyLaws LipschitzUP
  LipschitzBasic
  EuclideanLipschitzRectifiableImage RectifiableSetUP
  RectifiableFiniteHausdorffMass
  PolyhedralConvexCellDefinitions EuclideanSubmanifoldUP
  SubmanifoldOpenRestriction
  SubmanifoldBorel HausdorffMeasure HausdorffClosedCoverAgreement
  BorelRegularMeasureUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  NullLipschitzArea
  CurrentTangentPolyhedralInterior
  MetricBoundedClosureLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentChartPatchCarrier.
Variable R : realType.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i :=
  (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hNX i)).
Local Notation IT i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation H i := (@hausdorff_measure R (IT i) m).
Variable W : set (X m).
Hypothesis hW : is_compact_polyhedral_region W.
Variables (f : X m -> X n) (g : X n -> X m).
Hypothesis hf : cancel f g.
Hypothesis hg : continuous (g : XT n -> XT m).
Variable c : R.
Hypothesis hLip : @is_metric_lipschitz_bound R (IT m) (IT n) setT f c.
Local Notation B := (f @` (@setT (X m))).
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Local Notation Int := (norm_domain_interior (NX m) W).
Local Notation O := (g @^-1` Int).
Local Notation A := (B `&` O).

(** Source for [current_tangent_chart_patch_carrier]:
    The exceptional set comes from the actual affine hyperplanes of the
    original compact polyhedral source, and the same proper chart
    parameterization produces the whole patch. This supports Federer
    4.3.17(1), pp. 457–458. *)
Theorem current_tangent_chart_patch_carrier :
  [/\ @open (XT n) O, A = f @` Int,
    @is_euclidean_submanifold R n m 1 A,
    is_measure_m_rectifiable (H n) m A &
    measure_measurable (H n) A /\
    H n ((f @` W) `\` A) = 0%E].
Proof.
have eInt : Int = @interior (XT m) W.
  apply/seteqP; split=> x.
  - exact: (@norm_domain_interior_neighbourhood R (X m) (NX m) (hNX m) W x).1.
  exact: (@norm_domain_interior_neighbourhood R (X m) (NX m) (hNX m) W x).2.
have hO : @open (XT n) O.
  rewrite eInt; exact: ((@continuousP (XT n) (XT m) g).1 hg _ (open_interior
  _)).
have eA : A = f @` Int.
  apply/seteqP; split=> y.
  - move=> [[x _ <-] hx]; exists x; last reflexivity.
    change (Int (g (f x))) in hx; by rewrite hf in hx.
  move=> [x hx <-]; split; first by exists x.
  by change (Int (g (f x))); rewrite hf.
have hA : @is_euclidean_submanifold R n m 1 A :=
  @euclidean_submanifold_open_restriction R n m 1 B O hB hO.
have hWC : @compact (IT m) W.
  have hC := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hW.1.
  by rewrite image_id in hC.
have [r hR] := @compact_norm_bounded R m W hWC.
have hB0 : metric_set_bounded (Int : set (IT m)).
  apply: (metric_bounded_subset (B := @metric_closed_ball R (IT m) 0 (Num.max
  r 0))).
  - move=> x hx; rewrite /metric_closed_ball /= inner_metric_distanceE
      sub0r inner_normN.
    apply: le_trans (hR x _) _; first exact:
      (@norm_domain_interior_member R (X m) (NX m) (hNX m) W x hx).
    by rewrite le_max lexx.
  apply: covering_closed_ball_bounded.
  by rewrite le_max lexx orbT.
have hFt : @is_metric_lipschitz R (IT m) (IT n) (Int : set (IT m)) f.
  apply: metric_lipschitz_of_bound.
  exact: (metric_lipschitz_bound_restrict (subsetT _) hLip).
have hRect := @euclidean_lipschitz_bounded_image_rectifiable R m (IT n) _ f
  hB0 hFt.
have hMeas := @borel_regular_borel_measurable R (IT n) (H n)
  (@hausdorff_measure_is_measure R (IT n) m)
  (@hausdorff_measure_borel_regular R (IT n) m) A
  (@euclidean_submanifold_borel R n m 1 A hA).
split=> //.
- rewrite eA; exact: rectifiable_hausdorff_measure_rectifiable hRect.
split; first exact hMeas.
have hNull := @current_tangent_polyhedral_region_interior R j W hW.
have h := @null_hausdorff_lipschitz_image R (IT m) (IT n) f c m
  (W `\` Int) hLip hNull.
apply: (measure_null_subset (@hausdorff_measure_is_measure R (IT n) m) _ h).
move=> y [[x hx <-] hN].
exists x; last reflexivity.
split; first exact hx.
move=> hx'; apply: hN; rewrite eA; by exists x.
Qed.
End CurrentTangentChartPatchCarrier.
