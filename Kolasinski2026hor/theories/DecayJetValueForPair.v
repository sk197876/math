(** Kolasiński, Lemma 10.5, equation (diff-sup).
    The value of the comparison difference is bounded by the
    Poincaré estimate and its first derivative on the half-ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanBallVolume InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormDifferentialUP NormRegularity NormRegularityOperations NormHigherDifferentialFirst
  NormOperatorNormUP Hom ContinuousMultilinearSealed ContinuousMultilinearOne ContinuousMultilinearZero
  CoveringFamilyUP MetricClosedBalls RegularityStatement RegularityJetPartials
  MeasureRestriction TotalScalarLpFiniteSeminorm.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import DecayCommonComparisonFamily DecayHeightLocalComparison
  DecayJetPairFromComparison DecayJetDifferenceEnergy DecayJetValueAtScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetValueForPair.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation U r := ([set x : T | NX (x-0) < r]).
Local Notation B r := (@metric_open_ball R T (0%R:T) r).
Local Notation K s := (@metric_closed_ball R T (0%R:T) (s/2)).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation J r f j := (@regularity_jet R m Y _ JP (U r) f j).
Local Notation Z j := (@ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation laws j := (@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Variables (Gamma0 : R) (Gamma : nat -> R) (dPhi dG : H -> Hom H R^o).
Variables (g : X -> Y) (v : R -> X -> Y) (F : R -> X -> H).
Local Notation solution r :=
  (@mk2_9_23_comparison_solution_data R k l Gamma0 Gamma dPhi dG r (U r) (hU r) g (v r) (F r)).
Local Notation E s :=
  (@mk2_9_24_larger_comparison_gradient_norm R k l s (v (4096*s)) (F (4096*s))).

Local Lemma ball_norm_ball r : B r=U r.
Proof. by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE. Qed.

Theorem mk2_10_5_value_estimate_for_comparison_pair (G C2 CHT : R) :
  0 <= G -> 0 <= C2 -> 0 <= CHT ->
  exists C0, 0 <= C0 /\
  forall s t zeta xi, 0 < s -> s <= t <= 2*s -> 0 <= zeta ->
    (forall r, 0 < r -> solution r) ->
    0 <= xi <= CHT*zeta -> 0 <= E s -> (E s)^+2 <= C2*s^+m*xi^+2 ->
    let d := fun x => v (32*s) x-v (32*t) x in
    (forall x, K s x -> ZN 1%N (J (32*s) d 1%N x) <= G*zeta) ->
    forall x, K s x -> ZN 0%N (J (32*s) d 0%N x) <= C0*s*zeta.
Proof.
move=> G0 C20 CHT0.
pose c := (32+64)*2*3*(Num.sqrt C2*CHT).
pose a := euclidean_unit_ball_volume R m*((2:R)^-1)^+m.
have c0 : 0 <= c by rewrite /c !mulr_ge0 ?addr_ge0 ?ler0n ?sqrtr_ge0.
pose c0G := c/Num.sqrt a+G.
exists c0G; split; first by rewrite /c0G addr_ge0 ?divr_ge0 ?sqrtr_ge0.
move=> s t zeta xi s0 /[dup] order /andP[st _] zeta0 comparisons xi_range E0 energy d first.
pose r := 32*s; pose a' := 32*t.
have r0 : 0 < r by rewrite /r mulr_gt0 ?ltr0n.
have t0 := lt_le_trans s0 st.
have a'0 : 0 < a' by rewrite /a' mulr_gt0 ?ltr0n.
have ra : r <= a' by rewrite /r /a' ler_pM2l ?ltr0n.
have in_a : U r `<=` U a' by move=> x near; exact: lt_le_trans near ra.
have in_r : K s `<=` U r.
  rewrite -ball_norm_ball.
  have sr : s < r by rewrite /r -{1}(mul1r s) ltr_pM2r ?ltr1n.
  have half_s : s/2 <= s by rewrite ler_pdivrMr ?ltr0n // -[leLHS]mulr1 ler_pM2l ?ler1n.
  have half_r := le_lt_trans half_s sr.
  by move=> x near; exact: le_lt_trans near half_r.
have [smooth_s _] := comparisons r r0.
have [smooth_t _] := comparisons a' a'0.
have smooth_t' j := @norm_class_open_restriction R X Y NX NY GX GY (U a') (U r) (v a') j in_a
  (hU r) (smooth_t j).
have smooth_d j : norm_class GX GY (U r) d j := norm_class_subtract (smooth_s j) (smooth_t' j).
have [_ [_ [_ [pair_L2 pair_bound]]]] := @mk2_10_5_pair_energy_of_comparison_family R k l
  Gamma0 Gamma dPhi dG g v F s t s0 order comparisons.
have [_ [_ normed]] := @mk2_10_5_normalised_difference_energy R m s C2 CHT zeta xi (E s) 0
  (finite_total_scalar_lp_norm (measure_restrict (@euclidean_lebesgue_measure R m) (U r)) (2:R)%:E
    (fun x : T => NY (d x)))
  s0 C20 CHT0 xi_range E0 energy (ltac:(by rewrite mulr_ge0 ?ler0n)) pair_bound.
pose D x := continuous_multilinear_one_operator (laws 1%N) (J r d 1%N x).
have deriv x : K s x -> has_norm_differential NX NY (U r) d x (D x).
  move=> near.
  apply: (@norm_higher_differential_first R X Y NX NY GX GY
    (fun j => Z j) (fun j => ev j) (fun j => ZN j) (fun j => laws j) (U r) d x _).1.
  exact: (@regularity_jet_actual R m Y _ JP (U r) d 1%N x (smooth_d 1%N) (in_r x near)).
have deriv_bound x h : K s x -> NY (D x h) <= (G*zeta)*NX h.
  move=> near.
  apply: le_trans (norm_operator_bound (continuous_multilinear_one_norm_laws (laws 1%N) (J r d 1%N x)) h) _.
  exact: (@ler_wpM2r R _ (inner_norm_nonnegative IP h) _ _ (first x near)).
have same : B r = U r := ball_norm_ball r.
have estimate := @mk2_10_5_value_at_scale R m l s d c G zeta D s0 c0 G0 zeta0.
rewrite same in estimate.
have cap := estimate pair_L2 normed deriv deriv_bound.
move=> x near.
rewrite (continuous_multilinear_zero_norm GY (laws 0%N)).
have actual := @regularity_jet_actual R m Y _ JP (U r) d 0%N x (smooth_d 0%N) (in_r x near).
rewrite actual.2.
exact: cap x near.
Qed.

End DecayJetValueForPair.
