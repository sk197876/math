(** Kolasiński, Lemmas 9.11, 9.14 and 9.22. The projector obtained
    from the smooth cutoff of the twice-scale solution is its actual
    graph tangent projector on the base of the integration cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanHomOperator EuclideanRectangularAdjoint CoveringFamilyUP MetricClosedBalls HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormDifferentialUP NormDifferentialLocal NormDifferentialDirectional EllipticInwardBalls CurrentMapDifferential.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonCutoff DecayComparisonDifferentialField.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingComparisonProjector.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation proj S := (set_val (S : GA) : Hom (E n) (E n)).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (s : R) (w : X m -> X l) (chi : X m -> R^o).
Local Notation V r := (@metric_open_ball R (X m) 0 r).
Local Notation C r := (@metric_closed_ball R (X m) 0 r).
Local Notation U := [set x : X m | N m (x-0) < 64*s].
Local Notation D := (@current_map_differential R m l U w).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation tilt P := (fun z : GB => @euclidean_operator_norm R n n (proj z.2-proj (P (p z.1)))).
Local Notation cut := (@mk2_9_11_comparison_cutoff R m l (2*s) chi w).

Theorem mk2_9_22_twice_scale_comparison_projector :
  0 < s -> mk2_8_2_projections T p q -> norm_class_all_orders (GN m) (GN l) U w ->
  norm_class_all_orders (GN m) (@scalar_absolute_value_norm R) setT chi ->
  (forall x, N m x <= 3/2 -> chi x = 1) -> (forall x, 7/4 < N m x -> chi x = 0) ->
  exists P : X m -> GA, continuous (tilt P : GB -> R^o) /\ (forall z, 0 <= tilt P z <= 1) /\
    forall x y, C s x -> (proj (P x) y=y <-> range (j+hom_comp i (D x)) y).
Proof.
move=> s0 frame smooth_w smooth_chi plateau outside.
have positive : 0 < 2*s by rewrite mulr_gt0 ?ltr0n.
have radius : (32:R)*(2*s)=64*s by ring.
have smooth_raw : norm_class_all_orders (GN m) (GN l) [set x : E m | N m x < 32*(2*s)] w.
  have equal : [set x : E m | N m x < 32*(2*s)]=U.
    by apply/seteqP; split=> x; rewrite /mkset subr0 radius.
  by rewrite equal.
have [smooth agrees _] := @mk2_9_11_comparison_cutoff_properties R m l (2*s) chi w
  positive smooth_chi smooth_raw plateau outside.
have [Dc [P [actual_c fixed _ [continuous bounded]]]] :=
  @mk2_9_17_comparison_differential_field R m l T p q cut frame smooth.
have medium : V (2*s) `<=` U.
  move=> x near; move: near; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE=> near.
  apply: lt_le_trans near _.
  by rewrite ler_pM2r ?ler_nat.
have local x : V (2*s) x -> cut x=w x.
  move=> x_in; apply: agrees.
  have near : N m x < 2*s by move: x_in; rewrite /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN.
  apply: le_trans (ltW near) _.
  by move: s0; lra.
exists P; split=> //; split=> // x y Cx.
have near : V (2*s) x.
  apply: le_lt_trans Cx _.
  by rewrite -[s in s < _]mul1r ltr_pM2r ?ltr1n.
have interior := @elliptic_euclidean_ball_interior R m 0 (2*s) x near.
have cut_local := @norm_differential_restrict R (E m) (E l) (N m) (N l) setT (V (2*s)) cut x (Dc x)
  (fun _ _ => Logic.I) interior (actual_c x).
have raw_local := @norm_differential_restrict R (E m) (E l) (N m) (N l) U (V (2*s)) w x (D x)
  medium interior (@current_map_differential_actual R m l U w smooth_w x (medium x near)).
have cut_as_raw := @norm_differential_domain_agreement R (E m) (E l) (N m) (N l) (GN m) (V (2*s)) cut w x (Dc x) local cut_local.
have derivative_eq := @norm_differential_unique R (E m) (E l) (N m) (N l) (GN m) (GN l)
  (V (2*s)) w x (Dc x) (D x) cut_as_raw raw_local.
by rewrite -derivative_eq; exact: fixed.
Qed.

End DecayMatchingComparisonProjector.
