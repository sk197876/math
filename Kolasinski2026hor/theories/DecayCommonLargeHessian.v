(** Kolasiński, Lemmas 9.12 and 9.23.
    At comparison scale 128 s the ball of the homogeneous
    solution has radius 4096 s. The second derivative estimate
    on the closed ball of radius 256 s supplies the input used
    in the negative-norm comparison at scales s and 2 s. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm HilbertFormCompactness Hom RealNormUP NormDifferentialUP RegularityStatement
  CurrentMapDifferential EuclideanHomOperator ContinuousMultilinearSealed ContinuousMultilinearNorm
  MetricClosedBalls EuclideanLebesgueDimensions MeasureRestriction TotalScalarLpFiniteSeminorm RealPower.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import DecayCommonComparisonFamily DecayCommonComparisonSlopes DecaySetupScalars.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCommonLargeHessian.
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
Local Notation B r := (@metric_closed_ball R [the metricType R of T] (0%R:T) r).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation D r v := (@current_map_differential R m k (U r) v).
Local Notation jet r v := (@regularity_jet R m Y _ JP (U r) v 2%N).
Local Notation size := (@ContinuousMultilinear.norm R 2%N X Y NX NY GX GY).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation norm r F := (finite_total_scalar_lp_norm (measure_restrict Leb (U r)) (2:R)%:E (fun x : T => NH (F x))).
Local Notation cp := (@mk2_9_2_pinning_constant R m).
Local Notation Delta G0 G G8 := (@mk2_9_2_comparison_derivative_constant R m G0 (G 2%N) G8).
Local Notation data G0 G dPhi dG r := (@mk2_9_23_comparison_solution_data R n k G0 G dPhi dG r (U r) (hU r)).

Theorem mk2_9_23_large_comparison_hessian_from_tilt
    (s G0 G8 tilt epsilon Lambda gamma cstar : R) (G : nat -> R)
    (dPhi dG : H -> Hom H R^o) (g v : X -> Y) (F : X -> H) :
  let a := 4096*s in let delta := Delta G0 G G8 in
  0 < s -> 0 <= Lambda -> cp <= cstar -> cstar*Lambda <= 1/16 ->
  0 <= G0 -> 0 <= G 2%N -> 0 <= G8 -> data G0 G dPhi dG a g v F ->
  g 0=0 -> (forall x y, NY (g x-g y) <= Lambda*NX (x-y)) -> dG 0=0 ->
  norm a F <= G8*real_power (256*(128*s)) (m%:R/2)*tilt -> tilt <= epsilon ->
  delta*epsilon <= Lambda -> delta*epsilon <= gamma/Num.sqrt (8 * m%:R) ->
  forall z, B (256*s) z -> a*size (jet a v z) <= gamma/Num.sqrt (8 * m%:R).
Proof.
move=> a delta s0 Lambda0 cp_star small G00 G20 G80 family g0 lips zero energy tilt_cap Lambda_cap gamma_cap z z_ball.
pose t := 128*s.
have t0 : 0 < t by rewrite /t mulr_gt0 ?ltr0n.
have e_a : 32*t = a by rewrite /a /t; ring.
have e_z : 2*t = 256*s by rewrite /t; ring.
have d : data G0 G dPhi dG (32*t) g v F by rewrite e_a.
have cap : norm (32*t) F <= G8*real_power (256*t) (m%:R/2)*tilt by rewrite e_a.
have [estimate _ _] := @mk2_9_12_slopes_of_common_comparison_solution R n k t G0 G8 tilt epsilon Lambda gamma cstar G
  dPhi dG g v F t0 Lambda0 cp_star small G00 G20 G80 d g0 lips zero cap tilt_cap Lambda_cap gamma_cap.
have origin : B (4*t) 0.
  by change (is_true (mdist (0:T) 0 <= 4*t)); rewrite mdistxx mulr_ge0 ?ler0n ?ltW.
have in_ball : B (2*t) z by rewrite e_z.
have quantitative := estimate 0 z origin in_ball.
have op0 := real_seminorm_nonnegative (@euclidean_operator_norm_is_norm R m k).1 (D (32*t) v 0).
have less : (32*t)*size (jet (32*t) v z) <= @euclidean_operator_norm R m k (D (32*t) v 0)+(32*t)*size (jet (32*t) v z).
  by have := lerD op0 (lexx ((32*t)*size (jet (32*t) v z))); rewrite add0r.
have size_le := le_trans less quantitative.
rewrite e_a in size_le.
have delta0 : 0 <= delta.
  by rewrite /delta /mk2_9_2_comparison_derivative_constant !mulr_ge0 ?real_power_nonnegative ?addr_ge0.
exact: le_trans size_le (le_trans (@ler_wpM2l R delta delta0 _ _ tilt_cap) gamma_cap).
Qed.

End DecayCommonLargeHessian.
