(** Kolasiński, Lemmas 9.12 and 9.23. Use the derivative and
    pinning estimates on the chosen common-family solution.
    At 128 s the second differential is bounded on 256 s,
    as required for the mean comparison on 64 s. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm HilbertFormCompactness Hom RealNormUP NormDifferentialUP RegularityStatement
  CurrentMapDifferential EuclideanHomOperator ContinuousMultilinearSealed CoveringFamilyUP MetricClosedBalls
  HoQualitative EuclideanLebesgueDimensions MeasureRestriction TotalScalarLpFiniteSeminorm RealPower.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import DecayCommonComparisonFamily DecayComparisonSolutionEstimates DecaySetupScalars.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCommonComparisonSlopes.
Variables (R : realType) (n k : nat).
Local Notation m := n.+1.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R k).
Local Notation HP := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm HP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation U r := [set x : T | NX (x-0) < r].
Local Notation V r := (@metric_open_ball R [the metricType R of T] (0%R:T) r).
Local Notation B r := (@metric_closed_ball R [the metricType R of T] (0%R:T) r).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation hV r := (@ho_open_ball_interior R m (0%R:T) r).
Local Notation op := (@euclidean_operator_norm R m k).
Local Notation D A v := (@current_map_differential R m k A v).
Local Notation jet A v := (@regularity_jet R m Y _ JP A v 2%N).
Local Notation size := (@ContinuousMultilinear.norm R 2%N X Y NX NY GX GY).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation norm A F := (finite_total_scalar_lp_norm (measure_restrict Leb A) (2:R)%:E (fun x : T => NH (F x))).
Local Notation data G0 G dPhi dG r A hA := (@mk2_9_23_comparison_solution_data R n k G0 G dPhi dG r A hA).
Local Notation cp := (@mk2_9_2_pinning_constant R m).
Local Notation Delta G0 G G8 := (@mk2_9_2_comparison_derivative_constant R m G0 (G 2%N) G8).

Local Lemma balls_equal r : U r=V r.
Proof. by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE. Qed.

Theorem mk2_9_12_slopes_of_common_comparison_solution
    (s G0 G8 tilt epsilon Lambda gamma cstar : R) (G : nat -> R)
    (dPhi dG : H -> Hom H R^o) (g v : X -> Y) (F : X -> H) :
  let r := 32*s in let delta := Delta G0 G G8 in
  0 < s -> 0 <= Lambda -> cp <= cstar -> cstar*Lambda <= 1/16 ->
  0 <= G0 -> 0 <= G 2%N -> 0 <= G8 ->
  data G0 G dPhi dG r (U r) (hU r) g v F ->
  g 0=0 -> (forall x y, NY (g x-g y) <= Lambda*NX (x-y)) -> dG 0=0 ->
  norm (U r) F <= G8*real_power (256*s) (m%:R/2)*tilt -> tilt <= epsilon ->
  delta*epsilon <= Lambda -> delta*epsilon <= gamma/Num.sqrt (8 * m%:R) ->
  [ /\ (forall x y, B (4*s) x -> B (2*s) y -> op (D (U r) v x)+r*size (jet (U r) v y) <= delta*tilt),
    (forall x, B (4*s) x -> op (D (U r) v x) <= gamma/Num.sqrt (8 * m%:R)) &
    forall x, B (4*s) x -> NY (v x) <= cp*Lambda*s /\ cp*Lambda*s <= s/16 ].
Proof.
move=> r delta s0 Lambda0 cp_star small G00 G20 G80 solution g_origin g_lip dG_origin energy tilt_cap delta_cap slope_cap.
have transport (A : set T) (hA : forall x, A x -> norm_domain_interior NX A x) : A=V r ->
    data G0 G dPhi dG r A hA g v F -> data G0 G dPhi dG r (V r) (hV r) g v F.
  move=> e; subst A; by have -> : hA=hV r by apply: Prop_irrelevance.
have [smooth [Wg [Wv [trace [_ [compare [d_g [_ [first higher]]]]]]]]] := @transport _ _ (balls_equal r) solution.
have cap : norm (V r) F <= G8*real_power (256*s) (m%:R/2)*tilt by rewrite -(balls_equal r).
have h := @mk2_9_12_comparison_solution_estimates R m k s (hV r) v g F G0 (G 2%N) G8 tilt epsilon Lambda gamma cstar dG
  (ltn0Sn n) s0 Lambda0 cp_star small G00 G20 G80 smooth g_origin g_lip Wg Wv trace d_g dG_origin compare
  first (higher 2%N) cap tilt_cap delta_cap slope_cap.
by rewrite (balls_equal r); exact h.
Qed.

End DecayCommonComparisonSlopes.
