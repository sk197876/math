(** Kolasiński, Lemma 10.5, equation (jc:vbounds).
    The 7.6 estimates are uniform for the original comparison
    solutions because 9.12 bounds the barycentre energy. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm CoveringFamilyUP MeasureRestriction
  TotalScalarLpFiniteSeminorm RealPower RealPowerContinuity Hom.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import DecayCommonComparisonFamily AreaSchauderFinalEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetSolutionBounds.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation T := (inner_metric_space IP).
Local Notation U r := ([set x : T | inner_norm IP (x-0) < r]).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation mu r := (measure_restrict (@euclidean_lebesgue_measure R m) (U r)).
Local Notation energy r G := (finite_total_scalar_lp_norm (mu r) (2:R)%:E (fun x => inner_norm HP (G x))).
Variables (Gamma0 : R) (Gamma : nat -> R) (dPhi dG : H -> Hom H R^o).
Variables (g v : X -> Y) (F : X -> H).

Theorem mk2_10_5_uniform_comparison_jet_sum (s M : R) (j : nat) :
  0 < s -> 0 <= Gamma j -> 0 <= M ->
  @mk2_9_23_comparison_solution_data R k l Gamma0 Gamma dPhi dG (32*s) (U (32*s)) (hU (32*s)) g v F ->
  energy (32*s) F <= M*real_power (256*s) (m%:R/2) ->
  (mk2_7_6_sixteenth_ball_sum v (0%R:T) (32*s) j <=
    (Gamma j*M*real_power 8 (m%:R/2))%:E)%E.
Proof.
move=> s0 gamma0 M0 solution energy_bound.
have [_ [_ [_ [_ [_ [_ [_ [_ [_ estimate]]]]]]]]] := solution.
apply: le_trans (estimate j) _.
rewrite lee_fin.
have exponent_scale : real_power (32*s) (-(m%:R/2))*(M*real_power (256*s) (m%:R/2)) =
    M*real_power 8 (m%:R/2).
  have e : (256:R)*s=8*(32*s) by ring.
  have r0 : 0 < 32*s by rewrite mulr_gt0 ?ltr0n.
  rewrite e (@real_power_negative_exponent R (32*s) (m%:R/2) r0).
  rewrite (@real_power_product R 8 (32*s) (m%:R/2) (ler0n R 8) (ltW r0)).
  have p0 := real_power_strictly_positive (m%:R/2) r0.
  have pne : real_power (32*s) (m%:R/2) != 0 by rewrite (gt_eqF p0).
  by rewrite mulrCA [(_^-1)*(_*_)]mulrCA (mulVf pne) mulr1.
have weight0 := mulr_ge0 gamma0 (real_power_nonnegative (32*s) (-(m%:R/2))).
apply: le_trans (@ler_wpM2l R _ weight0 _ _ energy_bound) _.
have e : Gamma j*real_power (32*s) (-(m%:R/2))*(M*real_power (256*s) (m%:R/2)) =
    Gamma j*(real_power (32*s) (-(m%:R/2))*(M*real_power (256*s) (m%:R/2))) by ring.
by rewrite e exponent_scale mulrA.
Qed.

End DecayJetSolutionBounds.
