(** Kolasiński, Lemma 10.5, equation (jc:first).
    The weak equation, smallness and L² bounds on the actual
    comparison difference are the hypotheses of Lemma 6.24. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormDifferentialUP NormRegularity
  NormRegularityOperations RegularityStatement CurrentMapDifferential DifferenceQuotientBasics
  CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact ContinuousMultilinearSealed
  SymmetricForms EllipticSystemForms RegularityEquationRestrict RegularityHolderCalculus
  RegularityOmegaHolder RegularityLinearBallData HolderConstant HolderConstantCalculus
  HoStatement HoStepEstimate HoQualitative RealPower.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import DecayCommonComparisonFamily DecayJetComparisonEquation DecayJetInnerGradientEnergy
  DecayJetFirstInterior DecayJetPairFromComparison DecayHeightLocalComparison DecayJetDifferenceEnergy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetFirstForPair.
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
Local Notation TH := (inner_metric_space HP).
Local Notation U r := ([set x : T | NX (x-0) < r]).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation B r := (@metric_open_ball R T (0%R:T) r).
Local Notation K r := (@metric_closed_ball R T (0%R:T) r).
Local Notation D r f := (@current_map_differential R m l (U r) f).
Local Notation second r f x := (@ContinuousMultilinear.norm R 2%N X Y NX NY GX GY
  (@regularity_jet R m Y _ JP (U r) f 2%N x)).
Local Notation scaled r f s := (@ho_scaled_norm R T TH NH (D r f) (K s) s (1/2)).
Local Notation zero_source := (fun _ : X => (0:H)).
Local Notation solution Gamma0 Gamma dPhi dG g v F r :=
  (@mk2_9_23_comparison_solution_data R k l Gamma0 Gamma dPhi dG r (U r) (hU r) g (v r) (F r)).
Local Notation E s v F :=
  (@mk2_9_24_larger_comparison_gradient_norm R k l s (v (4096*s)) (F (4096*s))).

Local Lemma ball_norm_ball b : B b=U b.
Proof. by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE. Qed.

Theorem mk2_10_5_first_estimate_for_comparison_pair :
  exists eps Gamma4, 0 < eps /\ 0 < Gamma4 /\
  forall (kappa C Gamma0 : R) (Gamma : nat -> R) (Cauchy : R -> R)
      (dPhi dG : H -> Hom H R^o) (Hess : H -> A) (g : X -> Y) (v : R -> X -> Y) (F : R -> X -> H) s t Lambda C2 CHT zeta xi,
    0 < s -> s <= t <= 2*s -> 0 <= Lambda -> C * m%:R * Lambda <= eps ->
    @mk2_9_23_common_area_comparison_data R k l kappa C Gamma0 Gamma Cauchy dPhi dG Hess ->
    (forall r, 0 < r -> solution Gamma0 Gamma dPhi dG g v F r) ->
    (forall z, K (2*s) z -> (32*s)*second (32*s) (v (32*s)) z <= Lambda) ->
    (forall z, K (2*t) z -> (32*t)*second (32*t) (v (32*t)) z <= Lambda) ->
    0 <= C2 -> 0 <= CHT -> 0 <= xi <= CHT*zeta -> 0 <= E s v F -> (E s v F)^+2 <= C2*s^+m*xi^+2 ->
    let d := fun x => v (32*s) x-v (32*t) x in
    (scaled (32*s)%R d s <= (Gamma4*(Num.sqrt C2*CHT)*zeta)%:E)%E.
Proof.
have [eps [Gamma4 [eps0 [Gamma40 estimate]]]] := @mk2_10_5_homogeneous_first_estimate R m l (ltn0Sn k).
exists eps,(6*Gamma4); split; first exact eps0.
split; first by rewrite mulr_gt0 ?ltr0n.
move=> kappa C Gamma0 Gamma Cauchy dPhi dG Hess g v F s t Lambda C2 CHT zeta xi s0 /[dup] order /andP[st _] Lambda0 small data comparison Hess_s Hess_t
  C20 CHT0 xi_range E0 energy.
pose r := 32*s.
pose a := 32*t.
pose d : X -> Y := fun x => v r x-v a x.
have r0 : 0 < r by rewrite /r mulr_gt0 ?ltr0n.
have t0 := lt_le_trans s0 st.
have a0 : 0 < a by rewrite /a mulr_gt0 ?ltr0n.
have ra : r <= a by rewrite /r /a ler_pM2l ?ltr0n.
have br : 2*s < r by rewrite /r ltr_pM2r ?ltr_nat.
have left := comparison r r0.
have right := comparison a a0.
have [Bcoef [h [averages [W [strong [weak [bound threshold]]]]]]] :=
  @mk2_10_5_small_comparison_equation R k l kappa C Gamma0 Gamma Cauchy dPhi dG Hess g v F
    s t Lambda eps s0 st Lambda0 small data left right Hess_s Hess_t.
have [_ [pair_L2 [pair_bound _]]] :=
  @mk2_10_5_pair_energy_of_comparison_family R k l Gamma0 Gamma dPhi dG g v F s t s0 order comparison.
have inner_L2 := @mk2_10_5_inner_gradient_energy R k l Gamma0 Gamma dPhi dG g v F
  (2*s) r a _ (ltW br) ra left right pair_L2 pair_bound.
have [smooth_s _] := left.
have [smooth_t _] := right.
have contained : U r `<=` U a by move=> x near; exact: lt_le_trans near ra.
have smooth_w j := @norm_class_open_restriction R X Y NX NY GX GY (U a) (U r)
  (v a) j contained (hU r) (smooth_t j).
have smooth_d j : norm_class GX GY (U r) d j := norm_class_subtract (smooth_s j) (smooth_w j).
have inner : U (2*s) `<=` U r by move=> x near; exact: lt_trans near br.
have d_class := @norm_class_open_restriction R X Y NX NY GX GY (U r) (U (2*s))
  d 1%N inner (hU (2*s)) (smooth_d 1%N).
have inner_eq := @regularity_weak_equation_restrict R m l (U (2*s)) (U r) Bcoef zero_source d
  inner (hU (2*s)) (hU r) (smooth_d 1%N) weak.
have strong2 : (0:R)<1/2 by rewrite divr_gt0 ?ltr0n.
have weak2 : (1/2:R)<=1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
have h1 := @regularity_holder_class_of_class R m Y _ JP (U r) d 1%N (1/2)
  (hU r) strong2 weak2 (smooth_d 2%N).
have h0 := @regularity_holder_class_differential R m l (U r) d 0%N (1/2) (hU r) strong2 weak2 h1.
have subK : K (2*s) `<=` U r.
  rewrite -ball_norm_ball.
  by move=> x near; exact: le_lt_trans near br.
have finite := @regularity_holder_jet_zero_compact R m H _ HP (U r) (D r d) (1/2) h0 (K (2*s))
  (@euclidean_closed_metric_ball_compact R m (0%R:T) (2*s)) subK.
have small_ball : U (2*s) `<=` K (2*s) by rewrite -ball_norm_ball=> x Bx; exact: ltW Bx.
have grad_agree x : U (2*s) x -> D (2*s) d x=D r d x.
  move=> near.
  exact (@current_map_differential_open_subset R m l (U r) (U (2*s)) d x
    (smooth_d 1%N) inner (@gt_ball_norm_domain_interior R m 0 (2*s) x near)).
have finite_inner : (holder_constant (U (2*s)%R : set T) (D (2*s)%R d : T -> TH) (1/2) < +oo)%E.
  rewrite (@holder_constant_agree R T H _ HP (U (2*s)) (D (2*s) d) (D r d) (1/2) grad_agree).
  exact (le_lt_trans (@holder_constant_subset R T H _ HP (U (2*s)) (K (2*s)) (D r d) (1/2) small_ball) finite).
rewrite -ball_norm_ball in d_class inner_eq finite_inner.
have first_bound := estimate Bcoef d s h (6*E s v F) s0 (fun x _ => W x) bound threshold d_class finite_inner inner_eq inner_L2.
have eval_in : K s `<=` U (2*s).
  rewrite -ball_norm_ball.
  have s2s : s < 2*s by rewrite -{1}(mul1r s) ltr_pM2r ?ltr1n.
  by move=> x near; exact: le_lt_trans near s2s.
rewrite ball_norm_ball (@ho_scaled_norm_agree R T H _ HP NH (D (2*s) d) (D r d) (K s) s (1/2)
  (fun x Kx => grad_agree x (eval_in x Kx))) in first_bound.
have cap0 : 0 <= (32+64)*2*3*s*E s v F.
  exact: (mulr_ge0 (mulr_ge0 (mulr_ge0 (mulr_ge0 (addr_ge0 (ler0n R 32) (ler0n R 64))
    (ler0n R 2)) (ler0n R 3)) (ltW s0)) E0).
have [_ [normalised _]] := @mk2_10_5_normalised_difference_energy R m s C2 CHT zeta xi (E s v F) (6*E s v F) 0
  s0 C20 CHT0 xi_range E0 energy (lexx _) cap0.
change ((scaled r d s) <= ((6*Gamma4)*(Num.sqrt C2*CHT)*zeta)%:E)%E.
apply: le_trans first_bound _.
rewrite lee_fin.
have e1 : Gamma4*real_power s (- (m%:R/2))*(6*E s v F) =
  Gamma4*(real_power s (- (m%:R/2))*(6*E s v F)) by ring.
have e2 : (6*Gamma4)*(Num.sqrt C2*CHT)*zeta = Gamma4*(6*(Num.sqrt C2*CHT)*zeta) by ring.
rewrite e1 e2.
exact: (@ler_wpM2l R Gamma4 (ltW Gamma40) _ _ normalised).
Qed.

End DecayJetFirstForPair.
