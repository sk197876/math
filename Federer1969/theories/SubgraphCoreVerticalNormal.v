(** Federer (1969), 4.5.9(17), p. 490. At a height between two
    good levels with a common normal, the subgraph has the lifted
    horizontal normal. The two exceptional cylinders are controlled
    by the base sets occurring in the exterior-normal definition. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric Bilinear BilinearNegation EuclideanBlockCoordinates
  EuclideanBlockLinearMaps EuclideanBlockNorms EuclideanBlockLinear
  NormalTopSlab EuclideanLebesgueDimensions MeasureUP MeasureBasic
  MeasureFiniteClosure MeasureRestriction MeasureAlmostBasic
    BorelRegularMeasureUP
  TopologicalBorel PartialFunctionUP MeasureSetDensity CenteredBallRelations
  MetricClosedBalls MetricDensityZero MeasurableFunctionUP
    SummableRealFunctionUP
  EuclideanZeroDensityUnion SubgraphCurrentHead SubgraphApproximateHeight
  SubgraphHeightSliceGeometry SubgraphShearLipschitz SubgraphCoreCylinders
  SubgraphCoreEssentialBoundary
  SubgraphCoreJumpLevelDensity GaussGreenExteriorNormal
  GaussGreenExteriorNormalUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreVerticalNormal.
Variable R : realType.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n+1))).
Local Notation L k := (@euclidean_lebesgue_measure R k).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation p := (@normal_top_projection R n).
Local Notation h := (@normal_top_height R n).
Local Notation i := (@euclidean_first_injection R n 1).
Local Notation P a u := (@gauss_green_exterior_halfspace R n a u).
Local Notation Q a u := (@gauss_green_interior_halfspace R n a u).
Variable f : R_n R n -> R.
Hypothesis hF : is_measure_measurable_function (L n) (real_total_integrand f).
Local Notation G := (subgraph_current_region f).
Local Notation level s := ([set x : Z | s <= f x]).
Local Notation good := [set x : Z | subgraph_current_upper f x = (f x)%:E].

(** Source for [subgraph_core_horizontal_normal_pairing]: the
    lifted vector pairs with an ambient displacement through its
    first coordinates in Federer 4.5.9(17), p. 490. *)
Lemma subgraph_core_horizontal_normal_pairing (a z : X) (u : Z) :
  @euclidean_inner_product R (n+1) (z-a) (i u) =
    @euclidean_inner_product R n (p z - p a) u.
Proof.
rewrite /euclidean_first_injection
  -[z-a](@euclidean_block_splitK R n 1) euclidean_block_join_inner /=.
rewrite (bil0r (@euclidean_inner_bilinear R 1)) addr0 subgraph_projection_sub.
by [].
Qed.

(** Source for [subgraph_core_vertical_normal]: the last implication
    in the proof of 4.5.9(17), p. 490. Two good levels on opposite
    sides of the height determine the original exterior normal of G. *)
Theorem subgraph_core_vertical_normal (a : X) (u : Z) (r t : R) :
  r < h a < t ->
  @is_gauss_green_exterior_normal R n (level r) (p a) u ->
  @is_gauss_green_exterior_normal R n (level t) (p a) u ->
  @is_gauss_green_exterior_normal R (n+1) G a (i u).
Proof.
move=> /andP [hr ht] [hu [hrP _]] [_ [_ htQ]].
have hBad : measure_measurable (L n) (~` good).
  exact: (measure_null_measurable hm (@subgraph_approximate_upper_almost_equal R
    n f hF)).
have hE := @subgraph_core_exception_negligible R n f hF (p a).
have hLevel (s : R) : measure_measurable (L n) (level s).
  exact: (@subgraph_height_superlevel_measurable R n f s hF).
have hOpp : Q (p a) u = P (p a) (-u).
  apply/seteqP; split=> x;
    by rewrite /gauss_green_exterior_halfspace /gauss_green_interior_halfspace
      /=
      (bilNr (@euclidean_inner_bilinear R n)) oppr_gt0.
have huN : inner_norm (@euclidean_inner_productP R n) (-u) = 1.
  by rewrite inner_normN.
have hPlus : measure_measurable (L n) (P (p a) u).
  apply: (borel_regular_borel_measurable hm (euclidean_lebesgue_borel_regular R
    n)).
  exact: open_borel_set (@gauss_green_exterior_halfspace_open R n (p a) u hu).
have hMinus : measure_measurable (L n) (Q (p a) u).
  rewrite hOpp.
  apply: (borel_regular_borel_measurable hm (euclidean_lebesgue_borel_regular R
    n)).
  exact: open_borel_set (@gauss_green_exterior_halfspace_open R n (p a) (-u)
    huN).
pose E1 := (P (p a) u `&` level r) `|` ~` good.
pose E2 := (Q (p a) u `\` level t) `|` ~` good.
have h1 : measure_measurable (L n) E1.
  have hI := @measure_measurable_intersection R Z (L n) hm
    (P (p a) u) (level r) hPlus (hLevel r).
  exact: (@measure_measurable_union R Z (L n) hm _ _ hI hBad).
have h2 : measure_measurable (L n) E2.
  have hD := @measure_measurable_difference R Z (L n) hm
    (Q (p a) u) (level t) hMinus (hLevel t).
  exact: (@measure_measurable_union R Z (L n) hm _ _ hD hBad).
have hU1 := (@metric_density_zero_iff_upper_zero R Z n
  (measure_restrict (L n) (P (p a) u `&` level r)) (p a)
  (measure_restrict_is_measure hm _)).1 hrP.
have hU2 := (@metric_density_zero_iff_upper_zero R Z n
  (measure_restrict (L n) (Q (p a) u `\` level t)) (p a)
  (measure_restrict_is_measure hm _)).1 htQ.
have hZ1 := euclidean_zero_density_union
  (subgraph_core_centered_zero_of_upper_zero hU1) hE.
have hZ2 := euclidean_zero_density_union
  (subgraph_core_centered_zero_of_upper_zero hU2) hE.
pose d := Num.min (h a - r) (t - h a) / 2.
have hmin : 0 < Num.min (h a-r) (t-h a) by rewrite lt_min !subr_gt0 hr ht.
have hd : 0 < d by rewrite /d divr_gt0 // ltr0n.
have hHalf : d < Num.min (h a - r) (t - h a) by rewrite /d; lra.
have /andP [hD1 hD2] : (d < h a - r) && (d < t - h a).
  by move: hHalf; rewrite lt_min.
have hRange y : metric_closed_ball a d y -> r < h y < t.
  move=> hy; have hNorm := subgraph_core_height_ball_bound hy.
  move: hNorm; rewrite ler_norml=> /andP [hLower hUpper].
  apply/andP; split; clear -hD1 hD2 hLower hUpper; lra.
split; first by rewrite euclidean_first_injection_norm.
split.
- apply: (@subgraph_core_cylinder_density_zero R n _ E1 a d hd h1 hZ1).
  move=> y [hyP hyG] hBall; case: (pselect (good (p y))) => hyGood; last by
    right.
  left; split.
  - by move: hyP; rewrite /gauss_green_exterior_halfspace /=
    subgraph_core_horizontal_normal_pairing.
  change (is_true ((h y)%:E <= subgraph_current_upper f (p y))%E) in hyG.
  change (subgraph_current_upper f (p y) = (f (p y))%:E) in hyGood.
  rewrite hyGood lee_fin in hyG.
  exact: le_trans (ltW (andP (hRange y hBall)).1) hyG.
apply: (@subgraph_core_cylinder_density_zero R n _ E2 a d hd h2 hZ2).
move=> y [hyQ hyG] hBall; case: (pselect (good (p y))) => hyGood; last by right.
left; split.
- by move: hyQ; rewrite /gauss_green_interior_halfspace /=
  subgraph_core_horizontal_normal_pairing.
move=> hyLevel; apply hyG.
change (is_true ((h y)%:E <= subgraph_current_upper f (p y))%E).
change (subgraph_current_upper f (p y) = (f (p y))%:E) in hyGood.
rewrite hyGood lee_fin.
exact: le_trans (ltW (andP (hRange y hBall)).2) hyLevel.
Qed.
End SubgraphCoreVerticalNormal.
