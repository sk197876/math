(** Menne (2010), proof of Lemma 3.15(7)(a)(b), p. 399.
    Use the fibre identity of (4) and the original integral varifold
    in the sheetwise tangent formula. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricClosedBalls EuclideanLebesgueDimensions MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MetricDensities CoveringFamilyUP LipschitzUP TangentConeUP PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement
  AllardLocalVarifolds AllardLocalFirstVariation AllardRectifiableVarifolds.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements
  AffineMultiplePoints ApproximationStatement.
From Menne2012 Require Import Lemma57Statement Lemma57Geometry Approximation315Function
  Approximation315CoordinateSections Approximation315SheetTangents.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximationTangent.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R (n.+1+m)).
Local Notation X := (inner_metric_space IP).
Local Notation Xn := (inner_metric_space (@euclidean_inner_productP R n.+1)).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation E := (R_n R (n.+1+m)).
Local Notation F := (R_n R n.+1).
Local Notation G := (R_n R m).
Local Notation GP := (projection_grassmann R (n.+1+m) n.+1).
Local Notation GB := (grassmann_bundle R (n.+1+m) n.+1).
Local Notation point := (@grassmann_bundle_point R (n.+1+m) n.+1).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Variables (T : GP) (pi : Hom E F) (sigma : Hom E G).
Hypothesis projections : menne_3_14_projections T pi sigma.
Variables (a : X) (r : R) (h : \bar R).
Local Notation C := (menne_cylinder T a r h).
Local Notation U := (menne_ball_union C (2*r)).
Variable V : set (@metric_subset R GB (point @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation tangent := (@approximate_tangent_plane R (n.+1+m) n.+1 mu).
Local Notation variation := (@allard_local_total_first_variation R (n.+1+m) n.+1 U V).
Local Notation tilt := (menne_local_tilt T V).
Variables (Q : nat) (epsilon1 epsilon delta5 L : R).
Local Notation A := (C `\` menne_3_15_bad_set mu variation tilt C r epsilon1).
Local Notation H := (menne_3_15_H mu variation tilt C r epsilon delta5).
Local Notation Y := (menne_3_15_Y mu pi A Q a r).
Local Notation f := (menne_3_15_f mu pi sigma A Q).

(** The strong affine approximation at almost every full base point
    and the tangent-cone identity for every point of H over that point. *)
Theorem menne_3_15_7_ab_with_base :
  0 < r -> is_local_integral_varifold V -> measure_measurable Leb Y -> 0 <= L ->
  (forall y z, Y y -> Y z -> menne_matching_distance (f y) (f z) <= L * mdist y z) ->
  [set (pi x, sigma x) | x in H `&` pi @^-1` Y] = menne_qvalued_graph Y f ->
  measure_almost_everywhere_on Leb Y [set y |
    exists (values : 'I_Q -> Xm) (linear : 'I_Q -> Hom F G),
      let g := menne_affine_multiple_point values linear in
      [ /\ menne_approximate_affine_model Y f y g, f y = g 0,
        (forall (v : 'I_Q -> Xm) (D : 'I_Q -> Hom F G),
          (forall z, menne_affine_multiple_point v D z = g z) -> menne_equal_base_linear_parts v D) &
        forall x, H x -> pi x = y -> exists S : GP,
          partial_function_graph tangent x S /\
          [set (pi z, sigma z) | z in range (set_val S : Hom E E)] =
            norm_tangent_cone (@menne_join_norm R n.+1 m)
              (menne_qvalued_graph setT (fun z => g (z-y))) (y, sigma x)]].
Proof.
move=> r0 integral_V meas_Y L0 lip graph.
have open_U := @menne_ball_union_open R n.+1 m C (2*r).
have [j [k [pj [pk [qj [qk [norm_j [norm_k inverse]]]]]]]] :=
  menne_3_14_coordinate_sections projections.
apply: (@menne_3_15_7_ab_of_graph_with_base R n m Q U V pi sigma j k pj pk qj qk norm_j norm_k
  Y f H L inverse open_U integral_V meas_Y L0 lip).
- split; first exact: ler01.
  by move=> x y _ _; rewrite mul1r; exact: (menne_projection_distance projections x y).1.
- move=> x Hx Yx.
  have law : menne_qvalued_graph Y f (pi x, sigma x).
    by rewrite -graph; exists x.
  exact: law.2.
- move=> y z Yy atom_z.
  have [x [x_A x_pi] x_sigma] := menne_3_15_f_support Yy atom_z.
  have x_fibre : menne2012_fibre pi A y x by split.
  have [upper_x _] := menne_3_15_Y_theta Yy x_fibre.
  have positive_x : (0 < upper_metric_density n.+1 mu x)%E.
    by rewrite upper_x lte_fin ltr0n -(menne_3_15_f_at projections Yy x_fibre) x_sigma.
  have join_x : j y+k z = x by rewrite -x_pi -x_sigma inverse.
  rewrite join_x; split; last exact: positive_x.
  exists x; first exact: x_A.1.
  by rewrite /metric_open_ball /= mdistxx mulr_gt0.
Qed.

Theorem menne_3_15_7_ab :
  0 < r -> is_local_integral_varifold V -> measure_measurable Leb Y -> 0 <= L ->
  (forall y z, Y y -> Y z -> menne_matching_distance (f y) (f z) <= L * mdist y z) ->
  [set (pi x, sigma x) | x in H `&` pi @^-1` Y] = menne_qvalued_graph Y f ->
  measure_almost_everywhere_on Leb Y [set y |
    exists (values : 'I_Q -> Xm) (linear : 'I_Q -> Hom F G),
      let g := menne_affine_multiple_point values linear in
      [ /\ menne_approximate_affine_model Y f y g,
        (forall (v : 'I_Q -> Xm) (D : 'I_Q -> Hom F G),
          (forall z, menne_affine_multiple_point v D z = g z) -> menne_equal_base_linear_parts v D) &
        forall x, H x -> pi x = y -> exists S : GP,
          partial_function_graph tangent x S /\
          [set (pi z, sigma z) | z in range (set_val S : Hom E E)] =
            norm_tangent_cone (@menne_join_norm R n.+1 m)
              (menne_qvalued_graph setT (fun z => g (z-y))) (y, sigma x)]].
Proof.
move=> r0 integral_V meas_Y L0 lip graph.
have almost := @menne_3_15_7_ab_with_base r0 integral_V meas_Y L0 lip graph.
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono (@euclidean_lebesgue_is_measure R n.+1) _
  ((measure_almost_everywhere_on_implication _ _ _).1 almost)).
move=> y at_y inside.
have [v [D [model _ strong tangent_law]]] := at_y inside.
by exists v,D; split.
Qed.

End ApproximationTangent.
