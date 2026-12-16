(** Kolasiński, Lemmas 9.12 and 9.17. Use the actual derivative of
    the common comparison solution on the interior ball, and use
    the cutoff tangent field on the cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm EuclideanHomInnerCharts HilbertFormCompactness RealNormUP NormDifferentialUP NormDifferentialLocal NormRegularity
  EuclideanHomOperator EuclideanRectangularAdjoint MetricClosedBalls CoveringFamilyUP CurrentMapDifferential
  MeasureRestriction MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic.
From GT2001 Require Import PotentialMorreyMollification.
From Allard Require Import AllardGrassmann.
From MK2 Require Import VectorSobolevTrace Section8LemmaSetting DecayMatchingComparisonProjector
  DecayComparisonSobolevRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCommonComparisonField.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation Y := (inner_metric_space HP).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation proj F := (set_val (F : GA) : Hom (E n) (E n)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation U r := [set x : X m | N m (x-0) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation O r := (@metric_open_ball R (X m) 0 r).
Local Notation B r := (@metric_closed_ball R (X m) 0 r).
Local Notation Du r u := (@current_map_differential R m l (U r) u).
Local Notation W r := (@mk2_6_2_vector_w1p R m l (U r) (hU r) 2).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (v : X m -> X l) (chi : X m -> R^o).
Variables (r t : R).
Local Notation d := (32*r).
Local Notation slope := (@euclidean_operator_norm R m l).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation tilt P := (fun z : GB => @euclidean_operator_norm R n n (proj z.2-proj (P (p z.1)))).

Theorem mk2_9_17_comparison_field_of_dirichlet_solution :
  0 < r -> t <= r/2 -> mk2_8_2_projections T p q ->
  norm_class_all_orders (GN m) (@scalar_absolute_value_norm R) setT chi ->
  (forall x, N m x <= 3/2 -> chi x = 1) -> (forall x, 7/4 < N m x -> chi x = 0) ->
  norm_class_all_orders (GN m) (GN l) (U d) v -> W d v (Du d v) ->
  (forall x, B (4*r) x -> slope (Du d v x) <= 1/2) ->
  exists P : X m -> GA,
    [ /\ (forall x, O (4*r) x -> has_norm_differential (N m) (N l) (O (4*r)) v x (Du d v x)),
      (forall x, O t x -> slope (Du d v x) <= 1/2),
      (forall x y, B (r/2) x -> proj (P x) y=y <-> range (j+hom_comp i (Du d v x)) y),
      is_measure_measurable_function (measure_restrict Leb (O t)) (partial_function_total (fun x => (Du d v x : Y))) &
      continuous (tilt P : GB -> R^o) /\ forall z, 0 <= tilt P z <= 1 ].
Proof.
move=> r0 small frame smooth_chi plateau outside smooth sobolev bound.
have equal a : O a=U a.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
have half0 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
have twice : 64*(r/2)=d :> R.
  have regroup : 64*(r/2)=32*((r/2)*2) by ring.
  by rewrite regroup divfK ?pnatr_eq0.
have [P [cont [range_P fixed]]] :=
  @mk2_9_22_twice_scale_comparison_projector R m l T p q (r/2) v chi half0 frame
    (ltac:(by rewrite twice)) smooth_chi plateau outside.
rewrite twice in fixed.
have half_four : r/2 <= 4*r.
  rewrite ler_pdivrMr ?ltr0n //.
  have product : (4:R)*r*2=8*r by ring.
  by rewrite product -{1}(mul1r r) ler_pM2r ?ler1n.
have four_d : 4*r <= d by rewrite /d ler_pM2r ?ler_nat.
have OB : O (4*r) `<=` U d by move=> x near; move: near; rewrite equal => near; exact: lt_le_trans near four_d.
have t_d := le_trans small (le_trans half_four four_d).
have local_sob := @mk2_9_23_comparison_sobolev_restriction R m l t d t_d 2 v (Du d v) (ler1n R 2) sobolev.
exists P; split=> //.
- move=> x near.
  have interior : norm_domain_interior (N m) (O (4*r)) x.
    by move: near; rewrite equal; exact: (@gt_ball_norm_domain_interior R m 0 (4*r) x).
  exact: (@norm_differential_restrict R (E m) (E l) (N m) (N l) (U d) (O (4*r)) v x (Du d v x)
    OB interior (@current_map_differential_actual R m l (U d) v smooth x (OB x near))).
- move=> x near; apply: bound.
  exact: le_trans (ltW near) (le_trans small half_four).
by rewrite equal; exact local_sob.2.1.
Qed.

End DecayCommonComparisonField.
