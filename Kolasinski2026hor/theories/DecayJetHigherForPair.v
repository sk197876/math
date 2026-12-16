(** Kolasiński, Lemma 10.5, equation (diff-schauder).
    Apply 6.27 to the difference equation of the same two
    comparison solutions, with its actual averaged Hessian. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormRegularity NormRegularityOperations
  CurrentMapDifferential CoveringFamilyUP MetricClosedBalls ContinuousMultilinearSealed ContinuousMultilinearNorm
  RegularityStatement SymmetricForms EllipticSystemForms FrozenSystemStatements HoStatement HoStepEstimate HoScaledNormLaws
  RealPower.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import DecayCommonComparisonFamily DecayMeanComparisonStationaryFamily
  DecayHeightLocalComparison DecayJetComparisonEquation DecayJetFirstForPair
  DecayJetComparisonCoefficient DecayJetHigherInterior AreaSchauderFinalEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetHigherForPair.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm HP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation T := (inner_metric_space IP).
Local Notation U r := ([set x : T | NX (x-0) < r]).
Local Notation K r := (@metric_closed_ball R T (0%R:T) r).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation J r f j := (@regularity_jet R m Y _ JP (U r) f j).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation laws j := (@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation JT j := (@ho_jet_metric R m l j).
Local Notation second r f x := (ZN 2%N (J r f 2%N x)).
Local Notation D r f := (@current_map_differential R m l (U r) f).
Local Notation E s v F := (@mk2_9_24_larger_comparison_gradient_norm R k l s (v (4096*s)) (F (4096*s))).
Local Notation solution Gamma0 Gamma dPhi dG g v F r :=
  (@mk2_9_23_comparison_solution_data R k l Gamma0 Gamma dPhi dG r (U r) (hU r) g (v r) (F r)).
Local Notation zeroload := (fun _ : X => (0:H)).

Theorem mk2_10_5_higher_estimate_for_comparison_pair :
  exists eps, 0 < eps /\
  forall (kappa C Gamma0 : R) (Gamma : nat -> R) (Cauchy : R -> R)
      (dPhi dG : H -> Hom H R^o) (Hess : H -> A) q M C2 CHT, (0 < q)%N -> 0 <= M -> 0 <= C2 -> 0 <= CHT ->
    @mk2_9_23_comparison_integrand_differentials R k l dG Hess ->
    exists Gamma5, 0 <= Gamma5 /\
    forall (g : X -> Y) (v : R -> X -> Y) (F : R -> X -> H) s t Lambda zeta xi,
      0 < s -> s <= t <= 2*s -> 0 <= Lambda -> C * m%:R * Lambda <= eps -> 0 <= zeta ->
      @mk2_9_23_common_area_comparison_data R k l kappa C Gamma0 Gamma Cauchy dPhi dG Hess ->
      (forall r, 0 < r -> solution Gamma0 Gamma dPhi dG g v F r) ->
      (forall z, K (2*s) z -> (32*s)*second (32*s) (v (32*s)) z <= Lambda) ->
      (forall z, K (2*t) z -> (32*t)*second (32*t) (v (32*t)) z <= Lambda) ->
      (mk2_7_6_sixteenth_ball_sum (v (32*s)%R) (0%R:T) (32*s)%R q.+2 <= M%:E)%E ->
      (mk2_7_6_sixteenth_ball_sum (v (32*t)%R) (0%R:T) (32*t)%R q.+2 <= M%:E)%E ->
      0 <= xi <= CHT*zeta -> 0 <= E s v F -> (E s v F)^+2 <= C2*s^+m*xi^+2 ->
      let d := fun x => v (32*s) x-v (32*t) x in
      forall j x, (1 <= j <= q)%N -> K (s/2) x ->
        s^+j.-1 * ZN j (J (32*s) d j x) <= Gamma5*zeta.
Proof.
have [eps0 [e0 tower]] := @mk2_10_5_homogeneous_higher_estimate R m l (ltn0Sn k).
have [eps1 [G4 [e1 [G40 first]]]] :=
  @mk2_10_5_first_estimate_for_comparison_pair R k l.
pose eps := Num.min eps0 eps1.
exists eps; split; first by rewrite /eps lt_min e0 e1.
move=> kappa C Gamma0 Gamma Cauchy dPhi dG Hess q M C2 CHT q0 M0 C20 CHT0 integrand.
have [hG [hG0 estimate]] := tower q q0.
have [c [c0 cb]] := @mk2_10_5_coefficients_for_comparison_pair R k l dG Hess q M M0 integrand.
pose A0 := \sum_(i < q | (0 < i)%N) 2*c i.
have A00 : 0 <= A0 by apply: sumr_ge0=> i _; rewrite mulr_ge0 ?ler0n ?c0.
pose N4 := G4*(Num.sqrt C2*CHT).
have N40 : 0 <= N4 := mulr_ge0 (ltW G40) (mulr_ge0 (sqrtr_ge0 C2) CHT0).
pose N5 := hG*2^+q*(1+A0)^+q*N4.
have N50 : 0 <= N5 :=
  mulr_ge0 (mulr_ge0 (mulr_ge0 (ltW hG0) (exprn_ge0 q (ler0n R 2)))
    (exprn_ge0 q (addr_ge0 ler01 A00))) N40.
exists N5; split; first exact N50.
move=> g v F s t Lambda zeta xi s0 /[dup] st2 /andP[st _] Lambda0 small zeta0 data
  comparison Hess_s Hess_t sizes_s sizes_t xi_range E0 energy d.
pose r := 32*s; pose a := 32*t.
have t0 := lt_le_trans s0 st.
have r0 : 0 < r by rewrite /r mulr_gt0 ?ltr0n.
have a0 : 0 < a by rewrite /a mulr_gt0 ?ltr0n.
have sr : s < r by rewrite /r -{1}(mul1r s) ltr_pM2r ?ltr1n.
have ra : r <= a by rewrite /r /a ler_pM2l ?ltr0n.
have in_r : K s `<=` U r.
  move=> x near.
  have norm_bound : NX (x-0) <= s.
    by move: near; rewrite /metric_closed_ball /mkset metric_sym inner_metric_distanceE.
  exact: (le_lt_trans norm_bound sr).
have ks2 : K s `<=` K (2*s).
  move=> x near; apply: le_trans near _.
  by rewrite -{1}(mul1r s) ler_pM2r ?ler1n.
have left := comparison r r0.
have right := comparison a a0.
have [B [h [averages [W [strong [weak [holder threshold]]]]]]] :=
  @mk2_10_5_small_comparison_equation R k l kappa C Gamma0 Gamma Cauchy dPhi dG Hess g v F
  s t Lambda eps s0 st Lambda0 small data left right Hess_s Hess_t.
have hs : elliptic_coefficient_holder_bound (K s) B (1/2) h.
  split; first exact holder.1.
  by move=> x y Kx Ky; exact: holder.2 x y (ks2 x Kx) (ks2 y Ky).
have h_small : real_power s (1/2)*h <= eps0.
  have powers := @real_power_monotone R s (2*s) (1/2) (ltW s0)
    (ltac:(by rewrite -{1}(mul1r s) ler_pM2r ?ler1n)) (ltac:(by rewrite divr_gt0 ?ltr0n)).
  apply: le_trans (@ler_wpM2r R h holder.1 _ _ powers) _.
  apply: le_trans threshold _.
  by rewrite /eps ge_min lexx.
have [smooth_s _] := left.
have [smooth_t _] := right.
have [smooth_coeff [value difference]] := cb s t (v r) (v a) B s0 st smooth_s smooth_t sizes_s sizes_t
  (fun x u w _ => averages x u w).
have in_a : U r `<=` U a by move=> x near; exact: lt_le_trans near ra.
have smooth_t' := @norm_class_open_restriction R X Y NX NY GX GY (U a) (U r) (v a) 2%N in_a
  (hU r) (smooth_t 2%N).
have smooth_d : norm_class GX GY (U r) d 2%N := norm_class_subtract (smooth_s 2%N) smooth_t'.
have first_small : C * m%:R * Lambda <= eps1.
  apply: le_trans small _.
  by rewrite /eps ge_min lexx orbT.
have first_est := first kappa C Gamma0 Gamma Cauchy dPhi dG Hess g v F s t Lambda C2 CHT zeta xi s0 st2 Lambda0 first_small
  data comparison Hess_s Hess_t C20 CHT0 xi_range E0 energy.
pose p := real_power s (1/2).
have p0 : 0 < p := real_power_strictly_positive _ s0.
pose a_value j := c j/s^+j.
pose a_holder j := a_value j/p.
have a_value0 j : 0 <= a_value j :=
  divr_ge0 (c0 j) (exprn_ge0 j (ltW s0)).
have a_holder0 j : 0 <= a_holder j := divr_ge0 (a_value0 j) (ltW p0).
have high := estimate (U r) B d s h (N4*zeta) a_value a_holder s0 in_r (fun x _ => W x)
  hs h_small (fun x _ => strong x) smooth_d (fun u w => smooth_coeff u w q) weak
  a_value0 a_holder0 (mulr_ge0 N40 zeta0)
  (fun j x u w jq Kx => value j x u w (ltnW jq) (ks2 x Kx))
  (fun j x y u w jq Kx Ky => difference j x y u w (ltnW jq) (ks2 x Kx) (ks2 y Ky))
  first_est.
have coeff_sum : \sum_(i < q | (0 < i)%N) s^+(val i)*(a_value i+p*a_holder i)=A0.
  rewrite /A0; apply: eq_bigr=> i _.
  have pn : p != 0 by rewrite (gt_eqF p0).
  have sn : s^+(val i) != 0 by rewrite (gt_eqF (exprn_gt0 _ s0)).
  have cancels_holder : p*a_holder i=a_value i.
    by rewrite /a_holder mulrCA (mulfV pn) mulr1.
  have cancels_value : s^+(val i)*a_value i=c i.
    by rewrite /a_value mulrCA (mulfV sn) mulr1.
  by rewrite cancels_holder mulrDr !cancels_value mulrDl mul1r.
rewrite -/p coeff_sum in high.
move=> j x /andP[j0 jq] near.
have idx : (j.-1 < q)%N by rewrite -ltnS prednK.
pose i : 'I_q := Ordinal idx.
have ij : i.+1=j by rewrite /i /= prednK.
have ip : val i=j.-1 by [].
pose term (b : 'I_q) := ((s^+(val b))%:E*
  @ho_scaled_norm R T (JT b.+1) (ZN b.+1) (J r d b.+1) (K (s/2)) s (1/2))%E.
have term0 b : (0 <= term b)%E.
  apply: mule_ge0; first by rewrite lee_fin exprn_ge0 ?ltW.
  apply: le_trans _ (@ho_scaled_norm_ge_value R T (JT b.+1) (ZN b.+1)
    (J r d b.+1) (K (s/2)) s (1/2) x near).
  rewrite lee_fin.
  exact: (real_seminorm_nonnegative (continuous_multilinear_norm_is_norm GY (laws b.+1)).1 _).
have term_le : (term i <= \sum_b term b)%E.
  rewrite (bigD1 i) //=.
  apply: leeDl; by apply: sume_ge0=> b _; exact: term0 b.
have term_point := @ho_scaled_norm_ge_value R T (JT i.+1) (ZN i.+1)
  (J r d i.+1) (K (s/2)) s (1/2) x near.
have weight0 : (0 <= (s^+(val i))%:E)%E by rewrite lee_fin; exact: exprn_ge0 _ (ltW s0).
have term_point' := lee_wpmul2l weight0 term_point.
have point_bound := le_trans term_point' (le_trans term_le high).
by move: point_bound; rewrite -EFinM lee_fin ij ip /N5 mulrA.
Qed.

End DecayJetHigherForPair.
