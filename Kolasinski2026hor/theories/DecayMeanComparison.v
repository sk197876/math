(** Kolasiński, Lemma 9.23. Use Lemma 6.14 with the
    comparison solution and the barycentre, freezing the
    coefficients at the large-radius comparison solution.
    The energy estimate and the nonincrease of the negative
    norm give the two bounds in the manuscript. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness RealNormUP NormDifferentialUP NormDifferentialLocal Hom
  SymmetricForms SymmetricOperatorNorm EuclideanLebesgueDimensions EuclideanBallVolume
  EllipticSystemForms MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP Distributions.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace EllipticOperators Ellipticity NegativeNorms
  EnergyTestGradient ComparisonLoneEstimate ComparisonTraceEmbedding DecayNegativeNormRestriction DecayMeanComparisonAction
  DecayMeanComparisonEnergy DecayMeanComparisonScaling DecayComparisonSobolevRestriction DecayComparisonBoundaryData.
From Federer Require Import MeasureAlmostUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMeanComparison.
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
Local Notation GH := (inner_norm_real_norm HP).
Local Notation U r := [set x : T | NX (x-0) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu r := (measure_restrict Leb (U r)).
Local Notation L r p f := (total_scalar_lp (mu r) p%:E f).
Local Notation N r p f := (finite_total_scalar_lp_norm (mu r) p%:E f).
Local Notation W r := (@mk2_6_2_vector_w1p R m k (U r) (hU r) 2).
Local Notation Act r := (@mk2_6_2_L_action R m k (U r) (hU r) (U r)).
Local Notation Trace r := (@mk2_6_16_vector_w1p_zero_trace R m k (U r) (hU r) 2).
Local Notation DD r := (@distribution_space R X Y NX NY GX GY (U r) (hU r)).
Local Notation Neg r := (@mk2_6_6_negative_norm R m k (U r) (hU r) 0 +oo).
Local Notation grad_error D E := (fun x : T => NH (D x-E x)).
Local Notation diff g u := (fun x : T => NY (g x-u x)).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Local Notation Lap := (@mk2_6_5_laplacian_form R m k).

Definition mk2_9_23_mean_comparison_bounds (eps : R) (Gamma : R -> R) :=
  0 < eps <= 1/2 /\ (forall a, 0 <= a -> 0 < Gamma a) /\
  forall (s rho Lambda Lw defect : R) (dF : H -> Hom H R^o) (Hess : H -> S_m H R^o 2)
    (u g w : X -> Y) (F G Wd : X -> H) (S : DD (64*s)),
  let r := 32*rho in
  0 < s -> (rho = s \/ rho = 2*s) -> 0 <= Lambda -> 0 <= Lw -> r*Lw <= 1 -> 0 <= defect ->
  (forall z, (op (Hess z-Lap)%R <= eps%:E)%E) ->
  (forall z z', (op (Hess z-Hess z')%R <= (Lambda*NH (z-z'))%:E)%E) ->
  (forall t, exists L : H -> Hom H R^o,
    (forall z, has_norm_differential NH (fun z : R^o => `|z|) setT (fun q => dF q t) z (L z)) /\
    forall z s, L z s = elliptic_form_value (Hess z) s t) ->
  W r u F -> W r g G -> W r w Wd ->
  Trace r (fun x => u x-g x) (fun x => F x-G x) ->
  Act r dF F 0 -> Act (64*s) dF Wd 0 -> Act (64*s) dF G S ->
  (Neg ((64*s)%R) S <= defect%:E)%E ->
  L (64*s) 2 (grad_error G Wd) ->
  (forall z Dz, W r z Dz -> Act r dF Dz 0 -> N r 2 (grad_error F G) <= 3*N r 2 (grad_error G Dz)) ->
  (forall x, U r x -> has_norm_differential NX NY (U r) w x (Wd x)) ->
  (forall x y, U r x -> U r y -> NH (Wd x-Wd y) <= Lw*NX (x-y)) ->
  N r 2 (grad_error G F) <= 3*N (64*s) 2 (grad_error G Wd) /\
  (s^+m.+1)^-1*N s 1 (diff g u) <=
    64*Gamma Lambda*Num.max 1 (17*Lambda)*(s^+m)^-1*(defect+(N (64*s) 2 (grad_error G Wd))^+2).

Local Notation eps := (sval (cid (@mk2_6_14_lone_nonlinear_comparison R n k))).

Theorem mk2_9_23_mean_comparison_at_threshold :
  exists Gamma, mk2_9_23_mean_comparison_bounds eps Gamma.
Proof.
have [Gamma [eps_lo [_ [Gamma_pos source]]]] := svalP (cid (@mk2_6_14_lone_nonlinear_comparison R n k)).
exists Gamma; split=> //; split=> //.
move=> s rho Lambda Lw defect dF Hess u g w F G Wd S r s0 rho_value Lambda0 Lw0 Lw_cap defect0
  small lipschitz actual sob_u sob_g sob_w trace action_u action_large_w action_large_g defect_cap
  error_large energy diff_w gradient_w.
have r_step : s <= r <= 64*s.
  rewrite /r; apply/andP; case: rho_value=> ->.
  - by rewrite -[s in s <= _]mul1r !ler_pM2r // ler1n ler_nat.
  have e : (32:R)*(2*s) = 64*s by ring.
  by rewrite e -[s in s <= _]mul1r ler_pM2r // ler1n lexx.
have [s_le_r r_le_large] := andP r_step.
have r0 := lt_le_trans s0 s_le_r.
have inside : U r `<=` U (64*s).
  move=> x near; exact: (lt_le_trans near r_le_large).
pose res := @mk2_9_23_restrict_distribution R m k (U r) (U (64*s)) (hU r) (hU (64*s)) inside.
have action_w := @mk2_9_23_area_action_restriction R m k (U r) (U (64*s)) (hU r) (hU (64*s)) inside dF Wd 0 action_large_w.
change (Act r dF Wd (res 0)) in action_w.
have res_zero : res 0 = 0 := linear0 res.
rewrite res_zero in action_w.
have action_g := @mk2_9_23_area_action_restriction R m k (U r) (U (64*s)) (hU r) (hU (64*s)) inside dF G S action_large_g.
have [energy_first energy_second] := @mk2_9_23_mean_comparison_energy R m k r (64*s) u g w F G Wd dF
  r_le_large sob_u sob_g sob_w action_w error_large energy.
split; first exact energy_first.
have [valid_gw bound_gw] := @gt_ball_lp_restriction R m 0 2 r (64*s) (grad_error G Wd)
  ltac:(by rewrite ler1n) r_le_large error_large.
have measure_Leb := @euclidean_lebesgue_is_measure R m.
have m_large := measure_restrict_is_measure measure_Leb (U (64*s)).
have t0 := function_seminorm_nonnegative (@finite_total_scalar_lp_norm_laws R T _ m_large (2:R)%:E) error_large.
have m_r := measure_restrict_is_measure measure_Leb (U r).
have u0 := function_seminorm_nonnegative (@finite_total_scalar_lp_norm_laws R T _ m_r (2:R)%:E) valid_gw.
have valid_uw := @mk2_6_16_hom_difference_l2 R m k (U r) F Wd
  sob_u.2.1 sob_w.2.1 sob_u.2.2.2.1 sob_w.2.2.2.1.
have v0 := function_seminorm_nonnegative (@finite_total_scalar_lp_norm_laws R T _ m_r (2:R)%:E) valid_uw.
have [Lg [Lu [Lg_action [Lu_action estimate]]]] := @source 0 r (hU r) dF Hess g u w G F Wd
  Lambda 1 Lw r0 Lambda0 ler01 Lw0 Lw_cap small lipschitz actual sob_g sob_u trace diff_w gradient_w.
have Lu_zero : Lu = 0 := @mk2_6_2_L_unique R m k (U r) (hU r) (U r) dF F Lu 0 Lu_action action_u.
have Lg_res : Lg = res S := @mk2_6_2_L_unique R m k (U r) (hU r) (U r) dF G Lg (res S) Lg_action action_g.
rewrite Lu_zero Lg_res sub0r mulr1 in estimate.
have neg_le : (Neg r (res S) <= defect%:E)%E.
  exact: (le_trans (@mk2_9_23_negative_norm_restriction R m k (U r) (U (64*s))
    (hU r) (hU (64*s)) inside S) defect_cap).
have neg_opposite : (Neg r (-res S) <= defect%:E)%E.
  apply/(@mk2_6_6_negative_norm_le R m k (U r) (hU r) 0 +oo (-res S) defect)=> theta unit.
  have h := (@mk2_6_6_negative_norm_le R m k (U r) (hU r) 0 +oo (res S) defect).1 neg_le theta unit.
  by rewrite linearN normrN.
have inverse0 : 0 <= (r^+m)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
have coefficient0 : 0 <= Gamma Lambda*(r^+m)^-1 := mulr_ge0 (ltW (Gamma_pos Lambda Lambda0)) inverse0.
have coefficientE : (0 <= (Gamma Lambda*(r^+m)^-1)%:E)%E by rewrite lee_fin.
have estimate' := le_trans estimate (lee_wpmul2l coefficientE (leeD neg_opposite (lexx _))).
rewrite -?EFinD -?EFinM lee_fin in estimate'.
pose mass := euclidean_unit_ball_volume R m*r^+m.
have volume : mu r setT = mass%:E.
  rewrite /measure_restrict setIT.
  have same : U r = [set x : T | `|x-0| < r] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite same /mass euclidean_ball_measure.
have mass0 : 0 <= mass := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW r0)).
have lone := (@mk2_6_14_zero_trace_ltwo_to_lone R m k (U r) (hU r) mass _ _ mass0 volume trace).1.2.2.1.
have same : diff u g = diff g u by apply: funext=> x; rewrite -opprB inner_normN.
rewrite same in lone estimate'.
have [_ small_norm] := @gt_ball_lp_restriction R m 0 1 s r (diff g u) (lexx 1) s_le_r lone.
have bounds_gw : 0 <= N r 2 (grad_error G Wd) <= N (64*s) 2 (grad_error G Wd) by apply/andP; split.
have bounds_uw : 0 <= N r 2 (grad_error F Wd) <= 4*N (64*s) 2 (grad_error G Wd).
  by apply/andP; split; [exact v0|exact energy_second].
exact: (@mk2_9_23_restrict_mean_comparison R m s rho (Gamma Lambda) Lambda
  (N (64*s) 2 (grad_error G Wd)) (N r 2 (grad_error G Wd)) (N r 2 (grad_error F Wd)) defect
  (N s 1 (diff g u)) (N r 1 (diff g u)) s0 rho_value (ltW (Gamma_pos Lambda Lambda0)) Lambda0 t0
  bounds_gw bounds_uw defect0 small_norm estimate').
Qed.

Theorem mk2_9_23_mean_comparison :
  exists epsilon Gamma, mk2_9_23_mean_comparison_bounds epsilon Gamma.
Proof.
have [Gamma bound] := mk2_9_23_mean_comparison_at_threshold.
by exists eps,Gamma.
Qed.

Corollary mk2_9_23_mean_comparison_on_nested_balls :
  exists Gamma : R -> R, (forall a, 0 <= a -> 0 < Gamma a) /\
  forall (s rho Lambda Lw defect : R) (dF : H -> Hom H R^o) (Hess : H -> S_m H R^o 2)
    (u g w : X -> Y) (F G Wd : X -> H) (S : DD (64*s)),
  let r := 32*rho in let b := 64*s in
  0 < s -> (rho = s \/ rho = 2*s) -> 0 <= Lambda -> 0 <= Lw -> b*Lw <= 1 -> 0 <= defect ->
  (forall z, (op (Hess z-Lap)%R <= eps%:E)%E) ->
  (forall z z', (op (Hess z-Hess z')%R <= (Lambda*NH (z-z'))%:E)%E) ->
  (forall t, exists L : H -> Hom H R^o,
    (forall z, has_norm_differential NH (fun z : R^o => `|z|) setT (fun q => dF q t) z (L z)) /\
    forall z s, L z s = elliptic_form_value (Hess z) s t) ->
  W r u F -> W b g G -> W b w Wd ->
  Trace r (fun x => u x-g x) (fun x => F x-G x) ->
  Act r dF F 0 -> Act b dF Wd 0 -> Act b dF G S ->
  (Neg b S <= defect%:E)%E ->
  (forall z Dz, W r z Dz -> Act r dF Dz 0 -> N r 2 (grad_error F G) <= 3*N r 2 (grad_error G Dz)) ->
  (forall x, U b x -> has_norm_differential NX NY (U b) w x (Wd x)) ->
  (forall x y, U b x -> U b y -> NH (Wd x-Wd y) <= Lw*NX (x-y)) ->
  N r 2 (grad_error G F) <= 3*N b 2 (grad_error G Wd) /\
  (s^+m.+1)^-1*N s 1 (diff g u) <=
    64*Gamma Lambda*Num.max 1 (17*Lambda)*(s^+m)^-1*(defect+(N b 2 (grad_error G Wd))^+2).
Proof.
have [Gamma [_ [Gamma_pos source]]] := mk2_9_23_mean_comparison_at_threshold.
exists Gamma; split=> //.
move=> s rho Lambda Lw defect dF Hess u g w F G Wd S r b s0 rho_value Lambda0 Lw0 large_Lw defect0
  small lipschitz actual sob_u sob_g sob_w trace action_u action_w action_g defect_cap energy differential gradient.
have inside_r : r <= b.
  rewrite /r /b; case: rho_value=> ->.
  - by rewrite ler_pM2r // ler_nat.
  have h : (32:R)*(2*s) = 64*s by ring.
  by rewrite h.
have inside_U : U r `<=` U b by move=> x near; exact: lt_le_trans near inside_r.
have Lw_cap := le_trans (@ler_wpM2r R Lw Lw0 _ _ inside_r) large_Lw.
have p1 : 1 <= (2:R) by rewrite ler1n.
have small_g := @mk2_9_23_comparison_sobolev_restriction R m k r b inside_r 2 g G p1 sob_g.
have small_w := @mk2_9_23_comparison_sobolev_restriction R m k r b inside_r 2 w Wd p1 sob_w.
have error := @mk2_6_16_hom_difference_l2 R m k (U b) G Wd
  sob_g.2.1 sob_w.2.1 sob_g.2.2.2.1 sob_w.2.2.2.1.
have small_differential x : U r x -> has_norm_differential NX NY (U r) w x (Wd x).
  move=> xr; apply: (@norm_differential_restrict R X Y NX NY (U b) (U r) w x (Wd x)).
  - exact inside_U.
  - exact (@gt_ball_norm_domain_interior R m 0 r x xr).
  exact (differential x (inside_U x xr)).
have small_gradient x y : U r x -> U r y -> NH (Wd x-Wd y) <= Lw*NX (x-y).
  by move=> xr yr; exact: (gradient _ _ (inside_U x xr) (inside_U y yr)).
exact: (@source s rho Lambda Lw defect dF Hess u g w F G Wd S s0 rho_value Lambda0 Lw0 Lw_cap defect0
  small lipschitz actual sob_u small_g small_w trace action_u action_w action_g defect_cap error energy
  small_differential small_gradient).
Qed.

Corollary mk2_9_23_mean_comparison_of_dirichlet_pair :
  exists Gamma : R -> R, (forall a, 0 <= a -> 0 < Gamma a) /\
  forall (s rho Lambda Lw defect : R) (dF : H -> Hom H R^o) (Hess : H -> S_m H R^o 2)
    (u g w : X -> Y) (F G Glarge Wd : X -> H) (S : DD (64*s)),
  let r := 32*rho in let b := 64*s in
  0 < s -> (rho = s \/ rho = 2*s) -> 0 <= Lambda -> 0 <= Lw -> b*Lw <= 1 -> 0 <= defect ->
  (forall z, (op (Hess z-Lap)%R <= eps%:E)%E) ->
  (forall z z', (op (Hess z-Hess z')%R <= (Lambda*NH (z-z'))%:E)%E) ->
  (forall t, exists L : H -> Hom H R^o,
    (forall z, has_norm_differential NH (fun z : R^o => `|z|) setT (fun q => dF q t) z (L z)) /\
    forall z s, L z s = elliptic_form_value (Hess z) s t) ->
  W r u F -> W r g G -> W b g Glarge -> W b w Wd ->
  measure_almost_everywhere (mu r) [set x : T | has_norm_differential NX NY setT g x (G x)] ->
  measure_almost_everywhere (mu b) [set x : T | has_norm_differential NX NY setT g x (Glarge x)] ->
  Trace r (fun x => u x-g x) (fun x => F x-G x) ->
  Act r dF F 0 -> Act b dF Wd 0 -> Act b dF Glarge S ->
  (Neg b S <= defect%:E)%E ->
  (forall z Dz, W r z Dz -> Act r dF Dz 0 -> N r 2 (grad_error F G) <= 3*N r 2 (grad_error G Dz)) ->
  (forall x, U b x -> has_norm_differential NX NY (U b) w x (Wd x)) ->
  (forall x y, U b x -> U b y -> NH (Wd x-Wd y) <= Lw*NX (x-y)) ->
  N r 2 (grad_error Glarge F) <= 3*N b 2 (grad_error Glarge Wd) /\
  (s^+m.+1)^-1*N s 1 (diff g u) <=
    64*Gamma Lambda*Num.max 1 (17*Lambda)*(s^+m)^-1*(defect+(N b 2 (grad_error Glarge Wd))^+2).
Proof.
have [Gamma [Gamma_pos source]] := mk2_9_23_mean_comparison_on_nested_balls.
exists Gamma; split=> //.
move=> s rho Lambda Lw defect dF Hess u g w F G Glarge Wd S r b s0 rho_value Lambda0 Lw0 large_Lw defect0
  small lipschitz actual sob_u sob_g sob_large sob_w diff_g diff_large trace action_u action_w action_g
  defect_cap energy differential gradient.
have nested : r <= b.
  rewrite /r /b; case: rho_value=> ->.
  - by rewrite ler_pM2r // ler_nat.
  have h : (32:R)*(2*s) = 64*s by ring.
  by rewrite h.
have [trace_large energy_large] := @mk2_9_23_reuse_barycentre_gradient R m k r b u g F G Glarge dF
  nested diff_g diff_large sob_large sob_g sob_u trace energy.
exact: (@source s rho Lambda Lw defect dF Hess u g w F Glarge Wd S s0 rho_value Lambda0 Lw0 large_Lw defect0
  small lipschitz actual sob_u sob_large sob_w trace_large action_u action_w action_g defect_cap energy_large differential gradient).
Qed.

End DecayMeanComparison.
