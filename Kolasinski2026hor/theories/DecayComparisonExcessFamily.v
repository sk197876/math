(** Kolasiński, Remark 9.11. Use one tangent field for each
    comparison map, and take the supremum of its cylindrical tilt
    over positive comparison radii. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealNormUP HilbertFormCompactness NormRegularity EuclideanHomOperator EuclideanRectangularAdjoint
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP CurrentMapDifferential ExtendedPositivePower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds.
From MK2 Require Import Section8LemmaSetting DecayExcess DecayMatchingComparisonProjector DecaySupremum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonExcessFamily.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation proj F := (set_val (F : GA) : Hom (E n) (E n)).
Local Notation O r := (@metric_open_ball R (X m) 0 r).
Local Notation B r := (@metric_closed_ball R (X m) 0 r).
Local Notation U r := [set x : X m | N m (x-0) < r].
Local Notation Du r v := (@current_map_differential R m l (U r) v).
Variables (W : set (X n)) (V : set (@metric_subset R GB (pi @^-1` W)) -> \bar R).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (v : R -> X m -> X l) (chi : X m -> R^o).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation tilt P := (fun z : GB => @euclidean_operator_norm R n n (proj z.2-proj (P (p z.1)))).

Definition mk2_9_11_comparison_tilt (P : R -> X m -> GA) r :=
  fine (@mk2_9_8_psi R m l W T (0:X n) (r/2) V p (O (4*r)) (P r)).

Definition mk2_9_11_comparison_tilt_supremum (P : R -> X m -> GA) :=
  mk2_9_25_decay_supremum (mk2_9_11_comparison_tilt P).

Theorem mk2_9_11_tangent_field_of_comparison_family :
  mk2_8_2_projections T p q ->
  norm_class_all_orders (GN m) (@scalar_absolute_value_norm R) setT chi ->
  (forall x, N m x <= 3/2 -> chi x = 1) -> (forall x, 7/4 < N m x -> chi x = 0) ->
  (forall r, 0 < r -> norm_class_all_orders (GN m) (GN l) (U r) (v r)) ->
  exists P : R -> X m -> GA,
    forall r, 0 < r ->
      continuous (tilt (P r) : GB -> R^o) /\ (forall z, 0 <= tilt (P r) z <= 1) /\
      forall x y, B (r/2) x -> proj (P r x) y=y <-> range (j+hom_comp i (Du (32*r) (v (32*r)) x)) y.
Proof.
move=> frame smooth_chi plateau outside smooth.
have sample r : exists P : X m -> GA, 0 < r ->
    continuous (tilt P : GB -> R^o) /\ (forall z, 0 <= tilt P z <= 1) /\
    forall x y, B (r/2) x -> proj (P x) y=y <-> range (j+hom_comp i (Du (32*r) (v (32*r)) x)) y.
  case: (ltP 0 r)=> r0; last first.
    by exists (fun _ => T).
  have half0 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
  have large0 : 0 < 32*r by rewrite mulr_gt0 ?ltr0n.
  have radius : (64:R)*(r/2)=32*r.
    have regroup : (64:R)*(r/2)=32*((r/2)*2) by ring.
    by rewrite regroup divfK ?pnatr_eq0.
  have [P data] := @mk2_9_22_twice_scale_comparison_projector R m l T p q (r/2) (v (32*r)) chi half0 frame
    (ltac:(by rewrite radius; exact: smooth _ large0)) smooth_chi plateau outside.
  rewrite radius in data.
  by exists P.
have [P valid] := choice sample.
by exists P.
Qed.

Lemma mk2_9_11_comparison_tilt_supremum_bounds (P : R -> X m -> GA) t C :
  0 < t -> (forall r, 0 < r <= t -> mk2_9_11_comparison_tilt P r <= C) ->
  0 <= mk2_9_11_comparison_tilt_supremum P t <= C /\
  forall r, 0 < r <= t -> mk2_9_11_comparison_tilt P r <= mk2_9_11_comparison_tilt_supremum P t.
Proof.
move=> t0 bound.
have [lower upper] := @mk2_9_25_decay_supremum_specification R (mk2_9_11_comparison_tilt P) t C t0 bound.
have t_range : 0 < t <= t by rewrite t0 lexx.
have nonneg : 0 <= mk2_9_11_comparison_tilt P t.
  exact: (fine_ge0 (extended_positive_power_nonnegative _ _)).
split; last exact lower.
by rewrite (le_trans nonneg (lower t t_range)) (upper C bound).
Qed.

End DecayComparisonExcessFamily.
