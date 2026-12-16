(** Kolasiński, Lemma 10.5, equation (jet-cauchy).
    Combine the positive-order estimates and the Poincaré
    estimate for the actual comparison difference. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormRegularity
  CoveringFamilyUP MetricClosedBalls ContinuousMultilinearSealed RegularityStatement
  SymmetricForms RealPower RealPowerContinuity RealPowerNaturalHausdorff.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import DecayCommonComparisonFamily DecayMeanComparisonStationaryFamily
  DecayHeightLocalComparison DecayJetHigherForPair DecayJetValueForPair
  DecayJetDifference AreaSchauderFinalEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetLocalEstimates.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation T := (inner_metric_space IP).
Local Notation U r := ([set x : T | NX (x-0) < r]).
Local Notation B r := (@metric_open_ball R T (0%R:T) r).
Local Notation K r := (@metric_closed_ball R T (0%R:T) r).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation J r f j := (@regularity_jet R m Y _ JP (U r) f j).
Local Notation second r f x := (ZN 2%N (J r f 2%N x)).
Local Notation E s v F := (@mk2_9_24_larger_comparison_gradient_norm R k l s (v (4096*s)) (F (4096*s))).
Local Notation solution Gamma0 Gamma dPhi dG g v F r :=
  (@mk2_9_23_comparison_solution_data R k l Gamma0 Gamma dPhi dG r (U r) (hU r) g (v r) (F r)).
Local Notation A := (S_m H R^o 2).

Local Lemma ball_norm_ball r : B r=U r.
Proof. by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE. Qed.

Theorem mk2_10_5_local_comparison_jet_estimates :
  exists eps, 0 < eps /\
  forall (kappa C Gamma0 : R) (Gamma : nat -> R) (Cauchy : R -> R)
      (dPhi dG : H -> Hom H R^o) (Hess : H -> A) q M C2 CHT,
    (0 < q)%N -> 0 <= M -> 0 <= C2 -> 0 <= CHT ->
    @mk2_9_23_comparison_integrand_differentials R k l dG Hess ->
    forall (g : X -> Y) (v : R -> X -> Y) (F : R -> X -> H),
    exists GammaF, 1 <= GammaF /\
    forall s t Lambda zeta xi, 0 < s -> s <= t <= 2*s -> 0 <= Lambda ->
      C * m%:R * Lambda <= eps -> 0 <= zeta ->
      @mk2_9_23_common_area_comparison_data R k l kappa C Gamma0 Gamma Cauchy dPhi dG Hess ->
      (forall r, 0 < r -> solution Gamma0 Gamma dPhi dG g v F r) ->
      (forall z, K (2*s) z -> (32*s)*second (32*s) (v (32*s)) z <= Lambda) ->
      (forall z, K (2*t) z -> (32*t)*second (32*t) (v (32*t)) z <= Lambda) ->
      (mk2_7_6_sixteenth_ball_sum (v (32*s)%R) (0%R:T) (32*s)%R q.+2 <= M%:E)%E ->
      (mk2_7_6_sixteenth_ball_sum (v (32*t)%R) (0%R:T) (32*t)%R q.+2 <= M%:E)%E ->
      0 <= xi <= CHT*zeta -> 0 <= E s v F -> (E s v F)^+2 <= C2*s^+m*xi^+2 ->
      forall j x, (j <= q)%N -> K (s/2) x ->
        ZN j (J (32*s) (v (32*s)) j x - J (32*t) (v (32*t)) j x) <=
          GammaF*real_power s (1-j%:R)*zeta.
Proof.
have [eps [eps0 higher]] := @mk2_10_5_higher_estimate_for_comparison_pair R k l.
exists eps; split; first exact eps0.
move=> kappa C Gamma0 Gamma Cauchy dPhi dG Hess q M C2 CHT q0 M0 C20 CHT0 integrand g v F.
have [G [G0 estimate]] := higher kappa C Gamma0 Gamma Cauchy dPhi dG Hess q M C2 CHT q0 M0 C20 CHT0 integrand.
have [G' [G'0 value]] := @mk2_10_5_value_estimate_for_comparison_pair R k l Gamma0 Gamma dPhi dG
  g v F G C2 CHT G0 C20 CHT0.
pose GammaF := Num.max 1 (Num.max G G').
have gamma1 : 1 <= GammaF by rewrite /GammaF le_max lexx.
have gg : G <= GammaF by rewrite /GammaF !le_max lexx !orbT.
have gv : G' <= GammaF by rewrite /GammaF !le_max lexx !orbT.
exists GammaF; split; first exact gamma1.
move=> s t Lambda zeta xi s0 /[dup] order /andP[st _] Lambda0 small zeta0 data comparison
  Hess_s Hess_t sizes_s sizes_t xi_range E0 energy j x jq near.
pose r := 32*s; pose a := 32*t.
pose d := fun y => v r y-v a y.
have r0 : 0 < r by rewrite /r mulr_gt0 ?ltr0n.
have t0 := lt_le_trans s0 st.
have a0 : 0 < a by rewrite /a mulr_gt0 ?ltr0n.
have [smooth_s _] := comparison r r0.
have [smooth_t _] := comparison a a0.
have [smooth_diff same_jet] := @mk2_10_5_jet_difference_of_comparison_solutions R m l s t (v r) (v a) st
  (ltac:(by rewrite ball_norm_ball))
  (ltac:(by rewrite ball_norm_ball)).
have in_ball : B r x.
  have sr : s < r by rewrite /r -{1}(mul1r s) ltr_pM2r ?ltr1n.
  have half_s : s/2 <= s by rewrite ler_pdivrMr ?ltr0n // -[leLHS]mulr1 ler_pM2l ?ler1n.
  have half_r := le_lt_trans half_s sr.
  exact: le_lt_trans near half_r.
have difference : J r d j x = J r (v r) j x-J a (v a) j x.
  have same := same_jet j x in_ball.
  by rewrite !ball_norm_ball in same.
rewrite -difference.
have high := estimate g v F s t Lambda zeta xi s0 order Lambda0 small zeta0
  data comparison Hess_s Hess_t sizes_s sizes_t xi_range E0 energy.
case: j jq difference=> [|i] jq _.
- have first y : K (s/2) y -> ZN 1%N (J r d 1%N y) <= G*zeta.
    move=> near_y.
    by move: (high 1%N y (ltac:(by rewrite leqnn q0)) near_y); rewrite expr0 mul1r.
  have cap := value s t zeta xi s0 order zeta0 comparison xi_range E0 energy first x near.
  rewrite subr0 (@real_power_one_exponent R s (ltW s0)).
  exact: le_trans cap (@ler_wpM2r R _ zeta0 _ _
    (@ler_wpM2r R _ (ltW s0) _ _ gv)).
have b0 : 0 < s^+i by rewrite exprn_gt0.
have p : 1-(i.+1)%:R = -(i%:R:R) by rewrite -natr1; ring.
have cap := high i.+1 x (ltac:(by rewrite ltn0Sn jq)) near.
rewrite p (@real_power_negative_exponent R s i%:R s0).
rewrite (@real_power_natural_exponent R s i (ltW s0)).
have regroup : GammaF*(s^+i)^-1*zeta=(GammaF*zeta)/s^+i by ring.
rewrite regroup ler_pdivlMr // mulrC.
exact: le_trans cap (@ler_wpM2r R _ zeta0 _ _ gg).
Qed.

End DecayJetLocalEstimates.
