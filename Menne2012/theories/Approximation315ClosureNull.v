(** Menne (2010), proof of Lemma 3.15(5), pp. 395–396.
    Exclude short fibres from the closure, use (4) to place
    H over the closure in the good region, and apply coarea
    to lift the exceptional base null set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm Hom EuclideanProjectionMetric EuclideanProjectionSpace
  EuclideanRectangularAdjoint MetricSubsetBackground MetricClosedBalls
  CoveringFamilyUP MetricDensities PartialFunctionUP MeasureUP MeasureBasic
  TopologicalBorel BorelFamilyBasic LipschitzUP EuclideanLebesgueDimensions EuclideanBallVolume
  NonnegativeSum NormMetricScaleContinuity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement
  AllardLocalVarifolds AllardLocalFirstVariation AllardLocalWeightRegularity.
From Menne2010 Require Import MultilayerStatements MatchingMetric ApproximationStatement.
From Menne2012 Require Import Lemma57Statement Lemma57Geometry ProjectionPairGeometry
  Approximation315Borel Approximation315Balls Approximation315Function Approximation315Null
  Approximation315Height Approximation315GoodLimit Approximation315ClosureGeometry
  Approximation315GoodJacobian Approximation315FibreMass Approximation315ClosureShort.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ClosureNull.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n+m)).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation X := (inner_metric_space IP).
Local Notation Xn := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R (n+m) n).
Local Notation GA := (projection_grassmann R (n+m) n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation point := (@grassmann_bundle_point R (n+m) n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Variables (T : GA) (pi : Hom E (R_n R n)) (sigma : Hom E (R_n R m)).
Hypothesis projections : menne_3_14_projections T pi sigma.
Variables (a : X) (r : R) (h : \bar R).
Local Notation Tm := (set_val T : Hom E E).
Local Notation C := (menne_cylinder T a r h).
Local Notation U := (menne_ball_union C (2*r)).
Variable V : set (@metric_subset R GB (point @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R (n+m) n U V).
Local Notation tilt := (menne_local_tilt T V).
Variables (Q : nat) (epsilon1 epsilon delta5 : R).
Local Notation c := (1-n%:R*epsilon^+2).
Local Notation B := (menne_3_15_bad_set mu variation tilt C r epsilon1).
Local Notation A := (C `\` B).
Local Notation H := (menne_3_15_H mu variation tilt C r epsilon delta5).
Local Notation Y := (menne_3_15_Y mu pi A Q a r).
Local Notation f := (menne_3_15_f mu pi sigma A Q).
Local Notation pm := (fun x : X => (pi x : Xn)).
Local Notation base := (metric_closed_ball (pi a : Xn) r).
Local Notation positive := [set x : X | A x /\ (0 < upper_metric_density n mu x)%E].

Local Lemma projected_cylinder x : C x -> base (pm x).
Proof.
move=> Cx; change (mdist (pi a : Xn) (pi x) <= r).
rewrite (@menne_projection_distanceE R n m pi sigma a x).1.
exact: ((menne_cylinder_projections projections a x r h).1 Cx).1.
Qed.

Local Lemma closed_cylinder (height : \bar R) : closed (menne_cylinder T a r height).
Proof.
case: height=> [height| |].
- exact: (@menne_cylinder_closed R n m T pi sigma projections a r height).
- have -> : menne_cylinder T a r +oo%E = pm @^-1` base.
    apply/seteqP; split=> x.
    + move=> [a_x _]; change (mdist (pi a : Xn) (pi x) <= r).
      have [projection_norm _ _] := menne_projection_norms projections (x-a).
      by rewrite (@menne_projection_distanceE R n m pi sigma a x).1 -projection_norm.
    + move=> hx; split; last exact: leey.
      have [projection_norm _ _] := menne_projection_norms projections (x-a).
      change (is_true (mdist (pi a : Xn) (pi x) <= r)) in hx.
      by rewrite projection_norm -(@menne_projection_distanceE R n m pi sigma a x).1.
  apply: preimage_closed; last exact: metric_closed_ball_closed.
  move=> x _; apply: (@metric_fixed_lipschitz_continuous R X Xn pm 1 ler01).
  by move=> z w; rewrite mul1r; exact: (menne_projection_distance projections z w).1.
- have -> : menne_cylinder T a r -oo%E = set0.
    by apply/seteqP; split=> x // [_]; rewrite leeNy_eq.
  exact: closed0.
Qed.

(** Source for [menne_3_15_5_of_fibre_bounds]: Menne (2010),
    Lemma 3.15(5), p. 390, and its proof, pp. 395–396. The counting,
    Lipschitz, and nearby-sheet bounds are the preceding steps of
    the proof of 3.15. *)
Theorem menne_3_15_5_of_fibre_bounds (M s L d epsilon311 : R) :
  (0 < n)%N -> 0 < r -> 0 < epsilon1 <= epsilon -> 0 < c ->
  1 <= M -> 0 <= s -> 0 <= L -> 0 < d -> epsilon1 <= epsilon311 ->
  is_local_integral_varifold V -> menne_locally_bounded_variation V ->
  (mu U <= (M * omega * r ^+ n)%:E)%E ->
  menne_3_11_open_property m n Q M (1/4) s epsilon311 ->
  (forall Xs : set X, Xs `<=` A -> (forall x, Xs x -> menne2012_natural_density mu x) ->
    (forall x1 x2, Xs x1 -> Xs x2 -> N (Tm (x2-x1)) <= s*N (x2-x1)) ->
    (nonnegative_sum Xs (upper_metric_density n mu) <= (Q%:R)%:E)%E) ->
  (forall z w : Xn, Y z -> Y w ->
    menne_matching_distance (f z) (f w) <= L * mdist z w) ->
  (forall x, H x -> forall y, Y y -> metric_closed_ball (pm x) d y ->
    exists2 z, A z /\ pi z = y &
      (exists k : nat, (0 < k)%N /\ partial_function_graph (metric_density n mu) z (k%:R)%:E) /\
        N ((z-x) - Tm (z-x)) <= L * N (Tm (z-x))) ->
  Leb (closure Y `\` Y) = 0%E /\ mu (H `&` (pm @^-1` (closure Y `\` Y))) = 0%E.
Proof.
move=> n0 r0 /andP [e10 e1e] c0 M1 s0 L0 d0 e1_311 integral_V bounded_V
  mass_U property311 counting lip nearby.
have open_U := @menne_ball_union_open R n m C (2*r).
have finite_U : (mu U < +oo)%E by exact: le_lt_trans mass_U (ltry _).
have A_U : A `<=` U.
  move=> x [Cx _]; exists x=> //.
  by rewrite /metric_open_ball /= mdistxx mulr_gt0.
have borel_A := @menne_3_15_good_set_borel R n m T pi sigma a r h projections r0
  V epsilon1 integral_V bounded_V finite_U n0 e10.
have derivation_mu := allard_local_weight_derivation_measure open_U integral_V.1 finite_U.
have measure_variation := allard_local_total_first_variation_is_measure integral_V.1.
have [measure_tilt _] := menne_local_tilt_is_measure integral_V T.
have good_closed : closure positive `<=` A.
  exact (@menne_3_15_good_limit R n m mu variation tilt C r epsilon1
    derivation_mu measure_variation measure_tilt (@closed_cylinder h) e10).
have mass_w w (Yw : Y w) t (t_range : 0 < t < 2*r) :=
  @menne_3_15_full_fibre_ball_mass R n m T pi sigma projections a r h V epsilon1 Q
    M s epsilon311 w t r0 M1 s0 e1_311 integral_V bounded_V property311 mass_U Yw t_range.
have short_empty := @menne_3_15_closure_excludes_short R n m T pi sigma projections U V A Q a r L
  open_U integral_V
  finite_U r0 L0 good_closed lip mass_w.
have null_Y := menne_3_15_5_leb projections open_U integral_V A_U s0 counting short_empty.
split; first exact: null_Y.
have near_closure := @menne_3_15_H_closure_approach R n m T pi sigma projections
  mu A H Y L d L0 d0 nearby.
have in_A : H `&` (pm @^-1` (closure Y `\` Y)) `<=` A.
  by move=> x [Hx [cl_y _]]; apply: good_closed; exact: @near_closure x (conj Hx cl_y).
have [p_orth T_eq] := menne_projection_orthogonal projections.
pose p : orthogonal_projection_metric_space R (n+m) n := exist _ pi (mem_set p_orth).
have P_eq : hom_of_linear (euclidean_projection_linear p) = pi := hom_of_asK pi.
have T_p : hom_comp (euclidean_rectangular_adjoint (hom_of_linear (euclidean_projection_linear p)))
    (hom_of_linear (euclidean_projection_linear p)) = Tm by rewrite P_eq.
exact: (@menne_3_15_5_null_lift R n m T a r h V epsilon1 p T_p epsilon H
  (closure Y `\` Y) r0 (ltW e10) e1e c0 integral_V borel_A
  (fun x hA => projected_cylinder hA.1) in_A null_Y).
Qed.

End ClosureNull.
