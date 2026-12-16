(** Kolasiński, Lemma 9.22, equations (ip:Dv) and (ip:v1).
    Use the two solutions of Lemma 7.6. Restrict the larger equation
    and use the same gradient of the barycentre in both comparisons. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume InnerMetric
  InnerNorm EuclideanHomInnerCharts Hom HilbertFormCompactness RealNormUP NormMetric CoveringFamilyUP
  MetricClosedBalls LipschitzUP NormRegularity NormDifferentialUP NormDifferentialLocal CurrentMapDifferential EllipticInwardBalls
  MeasureUP MeasureBasic MeasureRestriction MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP MeasureLpAlmostEquality TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace EllipticOperators EnergyTestGradient ComparisonTraceEmbedding
  DecayComparisonRestriction DecayComparisonSobolevRestriction DecayComparisonBoundaryData DecayComparisonDifferenceBounds
  DecayComparisonDifferenceRepresentative DecayMatchingBaseBall DecayNormWeakGradient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonDifferenceDirichlet.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (R_n R m) (R_n R l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m l)).
Local Notation U r := [set x : X m | N m (x-0) < r].
Local Notation V r := (@metric_open_ball R (X m) 0 r).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation mu r := (measure_restrict Leb (U r)).
Local Notation L r p := (total_scalar_lp (mu r) (p:R)%:E).
Local Notation norm r p := (finite_total_scalar_lp_norm (mu r) (p:R)%:E).
Local Notation W r := (@mk2_6_2_vector_w1p R m l (U r) (hU r) 2).
Local Notation Tr r := (@mk2_6_16_vector_w1p_zero_trace R m l (U r) (hU r) 2).
Local Notation Act r := (@mk2_6_2_L_action R m l (U r) (hU r) (U r)).
Local Notation C r := (@metric_closed_ball R (X m) 0 r).
Local Notation grad r u := (@current_map_differential R m l (U r) u).
Local Notation error u w := (fun x : X m => N l (u x-w x)).
Local Notation graderr D E := (fun x : X m => NH (D x-E x)).
Variables (s Lambda : R) (g v w : X m -> X l) (G Glarge : X m -> H) (dG : H -> Hom H R^o).
Local Notation Dv := (grad (32*s) v).
Local Notation Dw := (grad (64*s) w).
Local Notation om := (@euclidean_unit_ball_volume R m).
Local Notation e := (om*s^+m).
Local Notation Actual D := [set x : X m | has_norm_differential (N m) (N l) setT g x (D x)].

Theorem mk2_9_22_comparison_difference_dirichlet_data :
  0 < s -> is_metric_lipschitz_bound (C s) v Lambda -> is_metric_lipschitz_bound (C s) w Lambda ->
  norm_class_all_orders (GN m) (GN l) (U (32*s)) v ->
  norm_class_all_orders (GN m) (GN l) (U (64*s)) w ->
  W (32*s) v Dv -> W (32*s) g G -> W (64*s) w Dw -> W (64*s) g Glarge ->
  measure_almost_everywhere (mu (32*s)) (Actual G) -> measure_almost_everywhere (mu (64*s)) (Actual Glarge) ->
  Tr (32*s) (fun x => v x-g x) (fun x => Dv x-G x) ->
  Tr (64*s) (fun x => w x-g x) (fun x => Dw x-Glarge x) -> Act (64*s) dG Dw 0 ->
  (forall z Dz, W (32*s) z Dz -> Act (32*s) dG Dz 0 ->
    norm (32*s) 2 (graderr Dv G) <= 3*norm (32*s) 2 (graderr G Dz)) ->
  L s 1 (error g v) /\ L s 1 (error g w) /\ L s 2 (graderr Dv Dw) /\
  L (32*s) 2 (graderr Glarge Dw) /\ norm s 2 (graderr Dv Dw) <= 4*norm (32*s) 2 (graderr Glarge Dw) /\
  exists (d : X m -> X l) (B : R), 0 <= B /\ 0 <= 2*Lambda /\
    (forall x, C s x -> d x=v x-w x) /\ (forall x, N l (d x) <= B) /\
    (forall x y, V s x -> V s y -> N l (d x-d y) <= (2*Lambda)*N m (x-y)) /\
    measure_almost_everywhere (mu s) [set x : X m | has_norm_differential (N m) (N l) (V s) d x (Dv x-Dw x)] /\
    norm s 1 (fun x => N l (d x)) <= norm s 1 (error g v)+norm s 1 (error g w).
Proof.
move=> s0 lip_v lip_w smooth_v smooth_w sob_v sob_g sob_w sob_large actual_g actual_large trace_v trace_w act_w compare.
have equal t : V t=U t.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
have s32 : s <= 32*s by rewrite -[s in s <= _]mul1r ler_pM2r ?ler1n.
have s64 : s <= 64*s by rewrite -[s in s <= _]mul1r ler_pM2r ?ler1n.
have nested : 32*s <= 64*s by rewrite ler_pM2r ?ler_nat.
have vol t : 0 < t -> 0 < om*t^+m /\ mu t setT=(om*t^+m)%:E.
  move=> t0; have [_ [_ [_ [volume [positive _]]]]] := @mk2_9_22_base_ball_data R k t setT t0.
  by split=> //; rewrite /measure_restrict setIT -equal.
have mean t u F A : s <= t -> Tr t (fun x => u x-g x) (fun x => F x-A x) -> L s 1 (error g u).
  move=> st trace.
  have [positive volume] := vol t (lt_le_trans s0 st).
  have trace1 := @mk2_6_14_zero_trace_ltwo_to_lone R m l (U t) (hU t) _ _ _ (ltW positive) volume trace.
  have size : (fun x : X m => N l (u x-g x)) = error g u.
    by apply: funext=> x; rewrite -opprB inner_normN.
  have hf := trace1.1.2.2.1; rewrite size in hf.
  exact: (@gt_ball_lp_restriction R m 0 1 s t _ (lexx 1) st hf).1.
have Lv := mean _ _ _ _ s32 trace_v.
have Lw := mean _ _ _ _ s64 trace_w.
have [_ compare_common] := @mk2_9_23_reuse_barycentre_gradient R m l (32*s) (64*s) v g Dv G Glarge dG
  nested actual_g actual_large sob_large sob_g sob_v trace_v compare.
have [w_small [stationary _]] := @mk2_9_23_restrict_smooth_comparison R m l w dG (64*s) (32*s) nested smooth_w sob_w act_w.
have g_small := @mk2_9_23_comparison_sobolev_restriction R m l (32*s) (64*s) nested 2 g Glarge (ler1n R 2) sob_large.
have Lenergy := @mk2_6_16_hom_difference_l2 R m l (U (32*s)) Glarge Dw
  g_small.2.1 w_small.2.1 g_small.2.2.2.1 w_small.2.2.2.1.
have [Lgrad grad_cmp] := @mk2_9_22_comparison_difference_gradient R m l g v w Glarge Dv Dw s (32*s) dG
  s32 sob_v g_small w_small stationary Lenergy compare_common.
split=> //; split=> //; split=> //; split=> //; split=> //.
have mu_measure := measure_restrict_is_measure LM (U s).
have [measured _] := @mk2_9_22_base_ball_data R k s setT s0.
have [mass0 volume] := vol s s0.
have derivative t u : s <= t -> norm_class_all_orders (GN m) (GN l) (U t) u ->
    measure_almost_everywhere (mu s) [set x : X m | has_norm_differential (N m) (N l) (V s) u x (grad t u x)].
  move=> st smooth.
  have inside : U s `<=` U t by move=> x near; exact: lt_le_trans near st.
  apply: (measure_almost_everywhere_mono mu_measure _ (@measure_restrict_outside_null R (X m) Leb LM (U s) (~` U s) (fun _ hx => hx))).
  move=> x near.
  change (has_norm_differential (N m) (N l) (V s) u x (grad t u x)).
  rewrite (equal s).
  have dx := @current_map_differential_actual R m l (U t) u smooth x (inside x near).
  exact (@norm_differential_restrict R (R_n R m) (R_n R l) (N m) (N l) (U t) (U s) u x (grad t u x)
    inside (@gt_ball_norm_domain_interior R m 0 s x near) dx).
have v_actual := @derivative (32*s) v s32 smooth_v.
have w_actual := @derivative (64*s) w s64 smooth_w.
rewrite -(equal s) in v_actual w_actual.
have [d [B [B0 [L0 [agrees [bounded [lip_d ded]]]]]]] := @mk2_9_22_comparison_difference_representative R m l s Lambda
  v w Dv Dw s0 lip_v lip_w v_actual w_actual.
pose f x := N l (d x).
have [_ [Lf2 _]] := @mk2_9_22_norm_weak_gradient_ltwo R m l (V s) d (fun x => Dv x-Dw x)
  (@elliptic_euclidean_ball_interior R m 0 s) e B (2*Lambda) (ltn0Sn k) (ltW mass0)
  ltac:(rewrite equal; exact volume) B0 L0 measured (fun x _ => bounded x) lip_d ded ltac:(rewrite equal; exact Lgrad).
rewrite equal in Lf2 ded.
have Lf := (@mk2_6_14_nonnegative_lone_from_ltwo R (X m) (mu s) mu_measure e (ltW mass0) volume f
  (fun x => inner_norm_nonnegative (IP l) _) Lf2).1.
have ae : measure_almost_everywhere (mu s) [set x | f x=error v w x].
  apply: (measure_almost_everywhere_mono mu_measure _ (@measure_restrict_outside_null R (X m) Leb LM (U s) (~` U s) (fun _ hx => hx))).
  move=> x near; rewrite /mkset /f agrees //.
  apply: ltW; by rewrite -equal in near.
have same : measure_almost_equal (mu s) (total_scalar_function f) (total_scalar_function (error v w)).
  apply: (measure_almost_everywhere_mono mu_measure _ ae)=> x hx.
  exists (f x); split; first reflexivity.
  exact: esym hx.
have equiv h := @total_scalar_lp_finite_equivalence R (X m) (mu s) mu_measure 1 h.
have Lvw := (equiv (error v w)).2 (@measure_lp_function_almost_equal R (X m) R^o (fun z : R^o => `|z|)
  (@scalar_absolute_value_norm R) (mu s) mu_measure 1 _ _ ((equiv f).1 Lf) same).
have norm_eq : norm s 1 f=norm s 1 (error v w).
  by rewrite /finite_total_scalar_lp_norm (@total_scalar_lp_norm_almost_equal R (X m) (mu s) mu_measure (1:R)%:E _ _ Lf Lvw ae).
exists d,B; split=> //; split=> //; split=> //; split=> //; split=> //; split; first by rewrite equal.
rewrite norm_eq; exact: (@mk2_9_22_comparison_difference_mean R m l g v w s Lvw Lv Lw).
Qed.

End DecayComparisonDifferenceDirichlet.
