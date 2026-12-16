(** Kolasiński, Lemmas 9.12 and 9.22. The Dirichlet solution and its
    differential are the same on the metric ball and the equivalent
    norm sublevel used in the Sobolev restriction proof. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm Hom EuclideanHomInnerCharts HilbertFormCompactness RealNormUP NormRegularity NormDifferentialUP
  CoveringFamilyUP HoQualitative CurrentMapDifferential MeasureRestriction MeasureAlmostUP TotalScalarLpFiniteSeminorm
  MetricClosedBalls FiniteCoordinates EuclideanHomOperator HomSpaceTopology InnerClosedBallConvex NormDifferentialConvexBound LipschitzUP.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace EllipticOperators.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayDirichletBallData.
Variables (R : realType) (m l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m l)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation D U u := (@current_map_differential R m l U u).
Local Notation W U hU := (@mk2_6_2_vector_w1p R m l U hU 2).
Local Notation Tr U hU := (@mk2_6_16_vector_w1p_zero_trace R m l U hU 2).
Local Notation Act U hU := (@mk2_6_2_L_action R m l U hU U).
Local Notation mu U := (measure_restrict Leb U).
Local Notation norm U f := (finite_total_scalar_lp_norm (mu U) (2:R)%:E f).

Definition mk2_9_22_dirichlet_comparison_data (U : set (X m))
    (hU : forall x, U x -> norm_domain_interior (N m) U x)
    (g u : X m -> X l) (G : X m -> H) (dG : H -> Hom H R^o) : Prop :=
  norm_class_all_orders (GN m) (GN l) U u /\ W U hU g G /\ W U hU u (D U u) /\
  Tr U hU (fun x => u x-g x) (fun x => D U u x-G x) /\ Act U hU dG (D U u) 0 /\
  measure_almost_everywhere (mu U) [set x : X m | has_norm_differential (N m) (N l) setT g x (G x)] /\
  forall w F, W U hU w F -> Act U hU dG F 0 ->
    norm U (fun x => NH (D U u x-G x)) <= 3*norm U (fun x => NH (G x-F x)).

Local Notation B r := (@metric_open_ball R (X m) 0 r).
Local Notation U r := [set x : X m | N m (x-0) < r].
Local Notation hB r := (@ho_open_ball_interior R m 0 r).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation C r := (@metric_closed_ball R (X m) 0 r).

Theorem mk2_9_22_dirichlet_ball_data r g u G dG :
  @mk2_9_22_dirichlet_comparison_data (B r) (hB r) g u G dG ->
  @mk2_9_22_dirichlet_comparison_data (U r) (hU r) g u G dG.
Proof.
have equal : B r=U r.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
move: (hB r); rewrite equal=> interior.
by have -> : interior=hU r by apply: Prop_irrelevance.
Qed.

Theorem mk2_9_22_comparison_lipschitz_from_derivative r t Lambda (u : X m -> X l) :
  t < r -> 0 <= Lambda -> norm_class_all_orders (GN m) (GN l) (U r) u ->
  (forall x, C t x -> @euclidean_operator_norm R m l (D (U r) u x) <= Lambda) ->
  is_metric_lipschitz_bound (C t) u Lambda.
Proof.
move=> tr Lambda0 smooth small.
split=> // x y Cx Cy; rewrite !inner_metric_distanceE.
apply: (@norm_differential_convex_bound R (E m) (E l) (N m) (N l) (GN m) (GN l)
  (U r) (C t) u Lambda (@inner_metric_closed_ball_convex R (E m) _ (IP m) 0 t) Lambda0 _ x y Cx Cy).
move=> z Cz; exists (D (U r) u z); split.
- apply: (@current_map_differential_actual R m l (U r) u smooth).
  change (is_true (N m (z-0) < r)).
  have near : N m (z-0) <= t by rewrite -inner_metric_distanceE metric_sym.
  exact: le_lt_trans near tr.
move=> a; apply: le_trans (hom_operator_norm_bound (IP m) (IP l) (@coordinate_basisP R m) (D (U r) u z) a) _.
exact: (@ler_wpM2r R (N m a) (inner_norm_nonnegative (IP m) a) _ _ (small z Cz)).
Qed.

End DecayDirichletBallData.
