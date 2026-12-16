(** Menne (2010), proof of Lemma 3.15(3), p. 393, and (5), p. 395.
    On A use the tilt inequality from the definition of B.
    The same lower bound on the Jacobian removes null base fibres. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm Hom EuclideanProjectionMetric EuclideanProjectionSpace
  EuclideanRectangularAdjoint MetricSubsetBackground MetricClosedBalls MetricDensities
  CoveringFamilyUP CoveringFamilyLaws MetricBoundedClosureLaws EuclideanBoundedRectifiability
  EuclideanClosedBallCompact EuclideanLebesgueDimensions EuclideanLebesgueCompactInner
  EuclideanHausdorffLebesgue
  HausdorffMeasure RectifiableSetUP RectifiableElementary MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP TopologicalBorel BorelFamilyBasic
  BorelRegularMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation
  AllardLocalVarifolds AllardLocalFirstVariation AllardLocalWeightRegularity
  AllardCompactnessStatement.
From Menne2010 Require Import MultilayerStatements ApproximationStatement.
From Menne2012 Require Import ProjectionPairGeometry Approximation315Borel Lemma57Geometry
  Approximation315CoareaCompact Approximation315Coarea Approximation315JacobianBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GoodJacobian.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R (n+m) n).
Local Notation GA := (projection_grassmann R (n+m) n).
Local Notation point := (@grassmann_bundle_point R (n+m) n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation HY := (@hausdorff_measure R Y n).
Variable T : GA.
Variables (a : X) (r : R) (h : \bar R).
Local Notation C := (menne_cylinder T a r h).
Local Notation U := (menne_ball_union C (2*r)).
Variable V : set (@metric_subset R GB (point @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R (n+m) n U V).
Local Notation tilt := (menne_local_tilt T V).
Variable epsilon1 : R.
Local Notation B := (menne_3_15_bad_set mu variation tilt C r epsilon1).
Local Notation A := (C `\` B).
Variable p : orthogonal_projection_metric_space R (n+m) n.
Local Notation pi := (euclidean_projection_linear p).
Local Notation P := (hom_of_linear pi).
Local Notation nu := (@menne_3_15_local_jacobian_measure R (n+m) n p U V).
Local Notation D := (@metric_closed_ball R Y (pi a) r).
Hypothesis projection_T :
  hom_comp (euclidean_rectangular_adjoint P) P =
  (set_val T : Hom (R_n R (n+m)) (R_n R (n+m))).

(** Source for [menne_3_15_good_set_jacobian_lower]: Menne (2010),
    proof of Lemma 3.15(3), p. 393. The displayed comparison of
    the two measures on A follows for each Borel test subset. *)
Theorem menne_3_15_good_set_jacobian_lower (epsilon : R) (S : set X) :
  0 < r -> 0 <= epsilon1 -> epsilon1 <= epsilon -> 0 < 1-n%:R*epsilon^+2 ->
  is_local_integral_varifold V -> borel_set S -> S `<=` A ->
  (((1-n%:R*epsilon^+2)%:E) * mu S <= nu S)%E.
Proof.
move=> r0 e10 e1e c0 integral_V borel_S S_A.
have open_U := @menne_ball_union_open R n m C (2*r).
have S_U : S `<=` U.
  move=> x Sx; exists x; first exact: (S_A x Sx).1.
  by rewrite /metric_open_ball /= mdistxx mulr_gt0.
have e0 := le_trans e10 e1e.
apply: (@menne_3_15_jacobian_lower R n m p T projection_T U V epsilon S
  open_U integral_V borel_S S_U e0 c0).
move=> x Sx posx.
have [Cx nBx] := S_A x Sx.
exists (2*r); split; first by rewrite mulr_gt0.
move=> t ht.
have tilt_bound :
    (tilt (metric_closed_ball x t) <= epsilon1%:E * mu (metric_closed_ball x t))%E.
  rewrite leNgt; apply/negP=> above.
  apply: nBx; split=> //; split=> //.
  by right; exists t.
have eE : (epsilon1%:E <= epsilon%:E)%E by rewrite lee_fin.
have ball0 := measure_nonnegative (allard_local_weight_is_measure integral_V.1)
  (@metric_closed_ball R X x t).
exact: le_trans tilt_bound (lee_wpmul2r ball0 eE).
Qed.

(** Source for [menne_3_15_5_null_lift]: Menne (2010), proof of
    Lemma 3.15(5), pp. 395–396. The inclusion of the relevant part
    of H in A is supplied by the preceding limit and graph argument. *)
Theorem menne_3_15_5_null_lift (epsilon : R) (S : set X) (N : set Y) :
  0 < r -> 0 <= epsilon1 -> epsilon1 <= epsilon -> 0 < 1-n%:R*epsilon^+2 ->
  is_local_integral_varifold V -> borel_set A -> (forall x, A x -> D (pi x)) ->
  S `&` (pi @^-1` N) `<=` A -> Leb N = 0%E ->
  mu (S `&` (pi @^-1` N)) = 0%E.
Proof.
move=> r0 e10 e1e c0 integral_V borel_A projected_A S_A null_N.
have open_U := @menne_ball_union_open R n m C (2*r).
have A_U : A `<=` U.
  move=> x [Cx _]; exists x; first exact: Cx.
  by rewrite /metric_open_ball /= mdistxx mulr_gt0.
have eq_HL : HY = Leb by apply: funext=> E; exact: (euclidean_hausdorff_spherical_lebesgue E).1.
have compact_D := @euclidean_closed_metric_ball_compact R n (pi a) r.
have meas_D : measure_measurable HY D.
  rewrite eq_HL.
  exact: (@borel_regular_borel_measurable R Y Leb (euclidean_lebesgue_is_measure R n)
    (euclidean_lebesgue_borel_regular R n) D
    (closed_borel_set (@metric_closed_ball_closed R Y (pi a) r))).
have rectifiable_D : is_measure_m_rectifiable HY n D.
  split; last by rewrite eq_HL;
    exact: (@radon_compact_finite R Y Leb (euclidean_lebesgue_radon R n) D compact_D).
  split; first exact: hausdorff_measure_is_measure.
  exists D; split; last by rewrite /measure_almost_included setDv measure_empty //; exact: hausdorff_measure_is_measure.
  exact: rectifiable_countably_rectifiable (euclidean_bounded_identity_rectifiable
    (@covering_closed_ball_bounded R Y (pi a) r (ltW r0))).
have no_mass := @menne_3_15_coarea_null_preimage R (n+m) n p U V A D N (1-n%:R*epsilon^+2)
  (leq_addr m n) open_U integral_V borel_A A_U rectifiable_D meas_D projected_A c0
  (fun E => @menne_3_15_good_set_jacobian_lower epsilon E r0 e10 e1e c0 integral_V) null_N.
apply: (measure_null_subset (allard_local_weight_is_measure integral_V.1) _ no_mass).
by move=> x hx; split; [exact: S_A x hx | exact: hx.2].
Qed.

End GoodJacobian.
