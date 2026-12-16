(** Kolasiński, Lemma 9.22. Use the actual comparison tangent
    on the radius-s cylinder and the local definition of psi(2s). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanHomInnerCharts FiniteCoordinates InnerMetric InnerNorm CoveringFamilyUP MetricClosedBalls EuclideanRectangularAdjoint
  EuclideanHomOperator NormDifferentialUP LipschitzUP LipschitzBasic MetricSubsetBackground
  MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureSubsetIntegral SummableRealFunctionUP CountingMeasure NonnegativeSum
  TotalScalarLpFiniteSeminorm RealPower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold AllardLocalVarifolds.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry DecayExcess DecayInterpolationMenne
  DecayDirichletBallData DecayMatchingInterpolationDirichlet DecayMatchingComparisonProjector DecayMatchingLocalPsi.
From GT2001 Require Import PotentialMorreyMollification.
From Federer Require Import HilbertFormCompactness RealNormUP NormRegularity CurrentMapDifferential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayInterpolationLocalComparison.
Variables (R : realType) (k l Q : nat) (J : countType).
Local Notation m := (k.+1).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation mR := (m%:R:R).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation adjp := (euclidean_rectangular_adjoint p).
Local Notation adjq := (euclidean_rectangular_adjoint q).
Local Notation proj S := (set_val (S : GA) : Hom (E n) (E n)).
Variables (s eps lambda lambda0 Lambda : R) (U0 K : set (X n)) (X0 : set (X m)).
Variable V : set (@metric_subset R GB (pi @^-1` U0)) -> \bar R.
Local Notation Vc := (@allard_local_base_cut R n m U0 V K).
Variables (B D : J -> set (X m)) (u : J -> X m -> X l).
Variables (f : X m -> menne_multiple_point_space (X l) Q) (g v w : X m -> X l).
Variables (G Dg : X m -> Hom (E m) (E l)) (chi : X m -> R^o).
Local Notation U := (@metric_open_ball R (X m) 0 s).
Local Notation U32 := (@metric_open_ball R (X m) 0 (32*s)).
Local Notation C := (@metric_closed_ball R (X m) 0 s).
Local Notation C2 := (@metric_closed_ball R (X m) 0 (2*s)).
Local Notation good := (C `&` X0).
Local Notation Y := (X0 `&` [set x | f x=menne_repeated_point Q (g x)]).
Local Notation mu := (measure_restrict Leb U).
Local Notation norm mu p := (finite_total_scalar_lp_norm mu (p:R)%:E).
Local Notation h v x := (menne_matching_distance (f x) (menne_repeated_point Q (v x))).
Local Notation error1 := (fun x : X m => N l (g x-v x)).
Local Notation error2 := (fun x : X m => N l (g x-w x)).
Local Notation Ub t := [set x : X m | N m (x-0) < t].
Local Notation deriv t u := (@current_map_differential R m l (Ub t) u).
Local Notation Dw := (deriv (64*s) w).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m l)).
Local Notation energy := (norm (measure_restrict Leb U32) 2 (fun x => NH (Dg x-Dw x))).
Local Notation e1 := (norm mu 1 error1).
Local Notation e2 := (norm mu 1 error2).
Local Notation cylinder := (@mk2_closed_cylinder R n m T (0:X n) s s).
Local Notation graph a := (fun x : X m => (adjp x+adjq (u a x):X n)).
Local Notation sheets := (fun S : set GB => nonnegative_sum setT (fun a => @set_varifold R n m (graph a @` D a) S)).
Local Notation slope := (@euclidean_operator_norm R m l).
Local Notation A := (@metric_open_ball R (X m) 0 (8*s)).
Local Notation psi P := (@mk2_9_8_psi R m l U0 T (0:X n) s V p A P).
Local Notation holes := (fine (Leb (C `\` X0))).

Local Notation hu t := (@gt_ball_norm_domain_interior R m 0 t).
Local Notation H := (Hom (E m) (E l)).
Local Notation HN d := (inner_norm_real_norm (IP d)).
Local Notation DData t := (@mk2_9_22_dirichlet_comparison_data R m l (Ub t) (hu t)).

Theorem mk2_9_22_interpolation_for_local_varifold (dG : H -> Hom H R^o) :
  (2 <= m)%N -> (0 < Q)%N -> 0 < s -> 0 < eps ->
  ((6:R)^+m+1)*eps <= lambda -> lambda <= lambda0 -> lambda0 <= omega/2 ->
  mk2_8_2_projections T p q -> allard_local_varifold V -> compact K -> K `<=` U0 -> cylinder `<=` K ->
  is_rectifiable_varifold Vc -> 0 <= Lambda <= 1/2 -> Lambda <= (Q%:R)^-1 ->
  X0 0 -> f 0=menne_repeated_point Q (0:X l) -> measure_measurable Leb X0 ->
  (Leb (C `\` Y) <= (((6:R)^+m+1)*eps*s^+m)%:E)%E ->
  is_metric_lipschitz_bound X0 f Lambda -> is_metric_lipschitz_bound X0 g Lambda ->
  is_metric_lipschitz_bound C2 v Lambda -> is_metric_lipschitz_bound C2 w Lambda ->
  (forall a, measure_measurable Leb (B a) /\ D a `<=` B a /\ Leb (B a `\` D a)=0%E /\
    metric_set_bounded (D a) /\ measure_measurable Leb (D a)) ->
  (forall a, is_metric_lipschitz_bound setT (u a) Lambda) ->
  (forall a x, B a x -> X0 x /\ menne_qpoint_support (f x) (u a x)) ->
  (forall x y, X0 x -> @counting_measure R J [set a | B a x /\ u a x=y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall S, (sheets S <= Vc S)%E) ->
  norm_class_all_orders (HN m) (@scalar_absolute_value_norm R) setT chi ->
  (forall x, N m x <= 3/2 -> chi x = 1) -> (forall x, 7/4 < N m x -> chi x = 0) ->
  DData (32*s) g v G dG -> DData (64*s) g w Dg dG ->
  (forall x, C x -> slope (Dw x) <= Lambda) ->
  exists P : X m -> GA,
    (forall x y, C x -> proj (P x) y=y <-> range (adjp+hom_comp adjq (Dw x)) y) /\
  real_power s (-((mR+2)/2))*norm (measure_restrict Leb good) 2 (fun x => h v x) <=
    4*Q%:R*(@mk2_9_22_interpolation_constant R m)*
      (real_power lambda mR^-1*(real_power s (-(mR/2))*Num.sqrt holes+fine (psi P)+real_power s (-(mR/2))*energy)+
       real_power lambda (-(1/2))*(real_power s (-mR-1)*(e1+e2))).
Proof.
move=> dim Q0 s0 eps0 min_lambda lambda_range lambda_cap frame local_V K_compact K_U C_K rect_V small Lambda_Q centre f0 meas_X missing_y
  lip_f lip_g lip_v lip_w domains lips support count ordered smooth_chi plateau outside left right slope_bound.
have [smooth_v [sob_g [sob_v [trace_v [_ [ordinary_g comparison]]]]]] := left.
have [smooth_w [sob_large [sob_w [trace_w [stationary [ordinary_large _]]]]]] := right.
have [P [continuous [bounded fixed]]] := @mk2_9_22_twice_scale_comparison_projector R m l T p q s w chi
  s0 frame smooth_w smooth_chi plateau outside.
exists P; split=> //.
have on_ball x : U x -> slope (Dw x) <= 1/2 /\
    (forall z, proj (P x) z=z <-> range (adjp+hom_comp adjq (Dw x)) z).
  move=> Ux; have Cx : C x := ltW Ux.
  split; first exact: le_trans (slope_bound x Cx) (andP small).2.
  by move=> z; exact: fixed x z Cx.
rewrite (@mk2_9_22_local_psi_twice_scale R m l T p q s U0 K V P s0 frame local_V K_compact K_U C_K).
exact (@mk2_9_22_interpolation_from_dirichlet_solutions R k l Q J T p q s eps lambda lambda0 Lambda Vc X0
  B D u f g v w G Dg P dG dim Q0 s0 eps0 min_lambda lambda_range lambda_cap frame rect_V small Lambda_Q centre f0 meas_X missing_y
  lip_f lip_g lip_v lip_w domains lips support count ordered on_ball continuous bounded
  smooth_v smooth_w sob_v sob_g sob_w sob_large ordinary_g ordinary_large trace_v trace_w stationary comparison).
Qed.

End DecayInterpolationLocalComparison.
