(** Menne (2010), Lemma 3.15(7)(a)–(d), pp. 391 and 399.
    Put the strong affine approximation, the tangent-cone identity
    and the two slope comparisons on the same set of full measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricClosedBalls EuclideanLebesgueDimensions MeasureUP
  MeasureAlmostUP MetricDensities CoveringFamilyUP LipschitzUP TangentConeUP PartialFunctionUP LipschitzConstant HomSpaceTopology EuclideanHomOperator MeasureAlmostBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement
  AllardLocalVarifolds AllardLocalFirstVariation AllardRectifiableVarifolds.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements
  AffineMultiplePoints ApproximationStatement AffineMetricSlope ApproximateAffineSlope.
From Menne2012 Require Import Lemma57Statement Lemma57Geometry Approximation315Function
  Approximation315Tangent Approximation315TangentSlope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximationTangentAll.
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

Local Notation op := (@euclidean_operator_norm R (n.+1+m) (n.+1+m)).
Local Notation gap S := (op ((set_val S : Hom E E)-(set_val T : Hom E E))).
Local Notation above y x := (H x /\ pi x = y).

Theorem menne_3_15_7 :
  (0 < Q)%N -> 0 < r -> is_local_integral_varifold V -> measure_measurable Leb Y -> 0 <= L ->
  (forall y z, Y y -> Y z -> menne_matching_distance (f y) (f z) <= L*mdist y z) ->
  [set (pi x, sigma x) | x in H `&` pi @^-1` Y] = menne_qvalued_graph Y f ->
  exists Lf, is_least_metric_lipschitz_constant Y f Lf /\
  measure_almost_everywhere_on Leb Y [set y |
    exists (values : 'I_Q -> Xm) (linear : 'I_Q -> Hom F G) (s maximum : R),
      let g := menne_affine_multiple_point values linear in
      [ /\ menne_approximate_affine_model Y f y g,
        (forall (v : 'I_Q -> Xm) (D : 'I_Q -> Hom F G),
          (forall z, menne_affine_multiple_point v D z = g z) -> menne_equal_base_linear_parts v D),
        forall x, above y x -> exists S : GP,
          partial_function_graph tangent x S /\
          [set (pi z, sigma z) | z in range (set_val S : Hom E E)] =
            norm_tangent_cone (@menne_join_norm R n.+1 m)
              (menne_qvalued_graph setT (fun z => g (z-y))) (y, sigma x) /\
          gap S <= s,
        0 <= s /\ menne_affine_metric_slope values linear (0 : F) = s%:E &
        (exists x S, above y x /\ partial_function_graph tangent x S /\ maximum = (gap S)^+2) /\
        (forall x S, above y x -> partial_function_graph tangent x S -> (gap S)^+2 <= maximum) /\
        s^+2 <= Q%:R*(1+Lf^+2)*maximum]].
Proof.
move=> Q0 r0 integral_V meas_Y L0 lip graph.
have [Lf [least _]] := @menne_least_lipschitz_of_bound R Xn (menne_multiple_point_space Xm Q)
  Y f L L0 lip.
have [Lf0 lip_f] := least_metric_lipschitz_bound least.
exists Lf; split; first exact: least.
have almost := @menne_3_15_7_ab_with_base R n m T pi sigma projections a r h V Q
  epsilon1 epsilon delta5 Lf r0 integral_V meas_Y Lf0 lip_f graph.
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono (@euclidean_lebesgue_is_measure R n.+1) _
  ((measure_almost_everywhere_on_implication _ _ _).1 almost)).
move=> y at_y Yy.
have [v [D [model base strong all_tangents]]] := at_y Yy.
pose A := menne_affine_multiple_point v D.
have strong_A : menne_equal_base_linear_parts v D by exact: (strong v D (fun _ => erefl _)).
have bound0 : (menne_affine_metric_slope v D (0:F) <= Lf%:E)%E.
  apply: (@menne_approximate_affine_slope_le_lipschitz R n.+1 m Q v D Y f y Lf Lf0 _ model).
  by move=> u w Yu Yw; rewrite -inner_metric_distanceE; exact: lip_f _ _ Yu Yw.
have parts i : exists x, above y x /\ sigma x = v i.
  have atom : menne_qpoint_support (A 0) (v i).
    rewrite /A /menne_affine_multiple_point; apply/menne_qpoint_supportE/tnthP.
    by exists i; rewrite tnth_mktuple linear0 addr0.
  have in_graph : menne_qvalued_graph Y f (y,v i) by split=> //; rewrite base.
  rewrite -graph in in_graph.
  have [x [Hx _] peq] := in_graph.
  have [px qx] := peq.
  by exists x; split=> //; split.
have atoms x : H x -> pi x = y -> menne_qpoint_support (A 0) (sigma x : Xm).
  move=> Hx p_x.
  have pair : menne_qvalued_graph Y f (pi x,sigma x).
    have Yx : Y (pi x) by rewrite p_x.
    by rewrite -graph; exists x; [exact: (conj Hx Yx) |].
  by move: pair.2; rewrite p_x base.
have [s [maximum [s0 [sE [small [attained [upper combined]]]]]]] :=
  @menne_3_15_7_cd_at R n.+1 m Q T pi sigma projections tangent H y v D Lf Q0 Lf0
    bound0 strong_A (fun i => ltac:(by have [x [[hx px] qx]] := parts i; exists x)) atoms all_tangents.
exists v,D,s,maximum; split=> //.
- move=> x [Hx px].
  have [S [Sx law]] := @all_tangents x Hx px.
  by exists S; split=> //; split=> //; exact: (@small x S Hx px Sx).
- split; first by have [x [S [Hx [px [tg eq]]]]] := attained; exists x,S; split=> //; split.
  split=> // x S [Hx px] tx.
  exact: (@upper x S Hx px tx).
Qed.

End ApproximationTangentAll.
