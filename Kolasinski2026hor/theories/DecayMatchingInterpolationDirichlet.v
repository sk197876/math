(** Kolasiński, Lemma 9.22. The Dirichlet comparisons of Lemma
    7.6 supply the difference and the two norm inequalities used
    to prove (ks-poincare). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanHomInnerCharts FiniteCoordinates InnerMetric InnerNorm CoveringFamilyUP MetricClosedBalls EuclideanRectangularAdjoint
  EuclideanHomOperator NormDifferentialUP EllipticInwardBalls LipschitzUP LipschitzBasic BorelFunctionUP RealMetricBackground
  MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureSubsetIntegral SummableRealFunctionUP CountingMeasure NonnegativeSum
  TotalScalarLpFiniteSeminorm RealPower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry DecayExcess DecayInterpolationMenne
  VectorSobolevTrace EllipticOperators DecayMatchingInterpolationOnGraphs DecayComparisonDifferenceDirichlet.
From GT2001 Require Import PotentialMorreyMollification.
From Federer Require Import HilbertFormCompactness RealNormUP NormRegularity CurrentMapDifferential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingInterpolationDirichlet.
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
Variables (s eps lambda lambda0 Lambda : R) (V : set GB -> \bar R) (X0 : set (X m)).
Variables (B D : J -> set (X m)) (u : J -> X m -> X l).
Variables (f : X m -> menne_multiple_point_space (X l) Q) (g v w : X m -> X l).
Variables (G Dg : X m -> Hom (E m) (E l)) (M : X m -> GA).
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
Local Notation tilt := (fun z : GB => @euclidean_operator_norm R n n (proj z.2-proj (M (p z.1)))).
Local Notation psi := (fine (@mk2_9_8_normalised_excess R s m
  (measure_subset_upper_integral V (pi @^-1` cylinder) (real_total_integrand (fun z => (tilt z)^+2))))).
Local Notation holes := (fine (Leb (C `\` X0))).

Local Notation hu t := (@gt_ball_norm_domain_interior R m 0 t).
Local Notation H := (Hom (E m) (E l)).
Local Notation W12 t := (@mk2_6_2_vector_w1p R m l (Ub t) (hu t) 2).
Local Notation Trace t := (@mk2_6_16_vector_w1p_zero_trace R m l (Ub t) (hu t) 2).
Local Notation Act t := (@mk2_6_2_L_action R m l (Ub t) (hu t) (Ub t)).
Local Notation mu_b t := (measure_restrict Leb (Ub t)).
Local Notation HN d := (inner_norm_real_norm (IP d)).
Local Notation actual F := [set x : X m | has_norm_differential (N m) (N l) setT g x (F x)].

Theorem mk2_9_22_interpolation_from_dirichlet_solutions (dG : H -> Hom H R^o) :
  (2 <= m)%N -> (0 < Q)%N -> 0 < s -> 0 < eps ->
  ((6:R)^+m+1)*eps <= lambda -> lambda <= lambda0 -> lambda0 <= omega/2 ->
  mk2_8_2_projections T p q -> is_rectifiable_varifold V -> 0 <= Lambda <= 1/2 -> Lambda <= (Q%:R)^-1 ->
  X0 0 -> f 0=menne_repeated_point Q (0:X l) -> measure_measurable Leb X0 ->
  (Leb (C `\` Y) <= (((6:R)^+m+1)*eps*s^+m)%:E)%E ->
  is_metric_lipschitz_bound X0 f Lambda -> is_metric_lipschitz_bound X0 g Lambda ->
  is_metric_lipschitz_bound C2 v Lambda -> is_metric_lipschitz_bound C2 w Lambda ->
  (forall a, measure_measurable Leb (B a) /\ D a `<=` B a /\ Leb (B a `\` D a)=0%E /\
    metric_set_bounded (D a) /\ measure_measurable Leb (D a)) ->
  (forall a, is_metric_lipschitz_bound setT (u a) Lambda) ->
  (forall a x, B a x -> X0 x /\ menne_qpoint_support (f x) (u a x)) ->
  (forall x y, X0 x -> @counting_measure R J [set a | B a x /\ u a x=y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall S, (sheets S <= V S)%E) ->
  (forall x, U x -> slope (Dw x) <= 1/2 /\
    (forall z, proj (M x) z=z <-> range (adjp+hom_comp adjq (Dw x)) z)) ->
  continuous (tilt : GB -> R^o) -> (forall z, 0 <= tilt z <= 1) ->
  norm_class_all_orders (HN m) (HN l) (Ub (32*s)) v ->
  norm_class_all_orders (HN m) (HN l) (Ub (64*s)) w ->
  W12 (32*s) v (deriv (32*s) v) -> W12 (32*s) g G ->
  W12 (64*s) w (deriv (64*s) w) -> W12 (64*s) g Dg ->
  measure_almost_everywhere (mu_b (32*s)) (actual G) -> measure_almost_everywhere (mu_b (64*s)) (actual Dg) ->
  Trace (32*s) (fun x => v x-g x) (fun x => deriv (32*s) v x-G x) ->
  Trace (64*s) (fun x => w x-g x) (fun x => deriv (64*s) w x-Dg x) -> Act (64*s) dG (deriv (64*s) w) 0 ->
  (forall z Dz, W12 (32*s) z Dz -> Act (32*s) dG Dz 0 ->
    norm (mu_b (32*s)) 2 (fun x => NH (deriv (32*s) v x-G x)) <= 3*norm (mu_b (32*s)) 2 (fun x => NH (G x-Dz x))) ->
  real_power s (-((mR+2)/2))*norm (measure_restrict Leb good) 2 (fun x => h v x) <=
    4*Q%:R*(@mk2_9_22_interpolation_constant R m)*
      (real_power lambda mR^-1*(real_power s (-(mR/2))*Num.sqrt holes+psi+real_power s (-(mR/2))*energy)+
       real_power lambda (-(1/2))*(real_power s (-mR-1)*(e1+e2))).
Proof.
move=> dim Q0 s0 eps0 min_lambda lambda_range lambda_cap frame rect_V small Lambda_Q centre f0 meas_X missing_y
  lip_f lip_g lip_v lip_w domains lips support count ordered comparison tilt_cont tilt_small
  smooth_v smooth_w sob_v sob_g sob_w sob_large actual_g actual_large trace_v trace_w act_w compare.
have equal t : @metric_open_ball R (X m) 0 t=Ub t.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
have C_C2 : C `<=` C2.
  move=> x near; apply: le_trans near _.
  by rewrite -[s in s <= _]mul1r ler_pM2r ?ler1n.
pose Dv := deriv (32*s) v.
have [L1 [L2 [LD [LE [diff_gradient representative]]]]] :=
  @mk2_9_22_comparison_difference_dirichlet_data R k l s Lambda g v w G Dg dG s0
    (metric_lipschitz_bound_restrict C_C2 lip_v) (metric_lipschitz_bound_restrict C_C2 lip_w)
    smooth_v smooth_w sob_v sob_g sob_w sob_large actual_g actual_large trace_v trace_w act_w compare.
have [diff [B0 [nonneg [Lips0 [values [bounded [lip_diff [diff_actual mean_bound]]]]]]]] := representative.
have U_in_large : U `<=` Ub (64*s).
  rewrite equal=> x near; apply: lt_le_trans near _.
  by rewrite -[s in s <= _]mul1r ler_pM2r ?ler1n.
have derivative_w x : Ub (64*s) x -> has_norm_differential (N m) (N l) (Ub (64*s)) w x (Dw x).
  exact: (@current_map_differential_actual R m l (Ub (64*s)) w smooth_w x).
rewrite -(equal s) in L1 L2 LD diff_actual mean_bound.
rewrite -(equal (32*s)) in LE.
have grad_bound : norm mu 2 (fun x => NH (Dv x-Dw x)) <= 4*energy.
  by rewrite (equal s) (equal (32*s)); exact: diff_gradient.
exact (@mk2_9_22_interpolation_on_comparison_graphs R k l Q J T p q s eps lambda lambda0 Lambda V X0 (Ub (64*s))
  B D u f g v w diff Dw (fun x => Dv x-Dw x) Dg M B0 (2*Lambda)
  dim Q0 s0 eps0 min_lambda lambda_range lambda_cap frame rect_V small Lambda_Q centre f0 meas_X missing_y
  lip_f lip_g lip_v lip_w domains lips support count ordered U_in_large derivative_w comparison tilt_cont tilt_small
  values nonneg Lips0 bounded lip_diff diff_actual L1 L2 LD LE mean_bound grad_bound).
Qed.

End DecayMatchingInterpolationDirichlet.
