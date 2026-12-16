(** MK2, Lemma 9.12, pinning estimate. The zero-trace
    Poincare inequality and the quadratic comparison with
    the zero map bound the L2 norm of the solution. Restrict
    to the smaller ball and use the anchor and slope estimates. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP NormDifferentialUP EuclideanHomInnerCharts
  CoveringFamilyUP MetricClosedBalls MeasureUP MeasureRestriction MeasureAlmostUP
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP
  RealPower.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace DecaySolutionPoincare DecaySolutionLipschitzEnergy
  DecaySolutionAnchor DecaySolutionPinning AreaDirichletGradientBound EllipticOperators.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySolutionPinningFromTrace.
Variables (R : realType) (k l : nat) (s Lambda cstar : R).
Local Notation E n := (R_n R n).
Local Notation IP n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (IP k)).
Local Notation N n := (inner_norm (IP n)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation H := (Hom (E k) (E l)).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation B r := (@metric_open_ball R X (0:X) r).
Local Notation mu r := (measure_restrict Leb (B r)).
Local Notation is_mu r := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R k) (B r)).
Local Notation r := (32*s).
Local Notation L t := (total_scalar_lp (mu t) (2:R)%:E).
Local Notation norm t := (finite_total_scalar_lp_norm (mu t) (2:R)%:E).
Local Notation volume := (fine (Leb (B r))).
Local Notation cp := (32 * real_power (16:R) (k%:R/2) * (1+6*Num.sqrt (k%:R:R))+6).
Hypothesis hB : forall x, B r x -> norm_domain_interior (N k) (B r) x.

Theorem mk2_9_12_comparison_pinning_from_trace (u g : E k -> E l) (Du Dg : E k -> H) :
  (0 < k)%N -> 0 < s -> 0 <= Lambda -> cp <= cstar -> cstar*Lambda <= 1/16 ->
  g 0 = 0 ->
  (forall x y, N l (g x-g y) <= Lambda*N k (x-y)) ->
  @mk2_6_2_vector_w1p R k l (B r) hB 2 g Dg ->
  @mk2_6_2_vector_w1p R k l (B r) hB 2 u Du ->
  @mk2_6_16_vector_w1p_zero_trace R k l (B r) hB 2 (fun x => u x-g x) (fun x => Du x-Dg x) ->
  measure_almost_everywhere (mu r) [set x : X | has_norm_differential (N k) (N l) setT g x (Dg x)] ->
  norm r (fun x => NH (Du x-Dg x)) <= 3*norm r (fun x => NH (Dg x)) ->
  (forall x y, N k x <= 4*s -> N k y <= 4*s -> N l (u x-u y) <= Lambda*N k (x-y)) ->
  forall x, N k x <= 4*s -> N l (u x) <= cp*Lambda*s /\ cp*Lambda*s <= s/16.
Proof.
move=> k0 s0 Lambda0 cp_star small centred g_lip sobolev_g sobolev_u trace differential energy u_lip.
have r0 : 0 < r by rewrite mulr_gt0 ?ltr0n.
have r_nonnegative : 0 <= 2*r by rewrite mulr_ge0 ?ler0n ?ltW.
have [bound_g bound_Dg] := @mk2_9_12_lipschitz_comparison_energy R k l r Lambda hB
  g Dg r0 Lambda0 centred g_lip sobolev_g differential.
have poincare := @mk2_9_12_comparison_vector_poincare R k l r hB
  (fun x => u x-g x) (fun x => Du x-Dg x) k0 r0 trace.
have difference_bound : norm r (fun x => N l (u x-g x)) <=
    (2*r)*(3*(Num.sqrt (k%:R:R)*Lambda*Num.sqrt volume)).
  have gradient_bound := le_trans energy (@ler_wpM2l R 3 (ler0n R 3) _ _ bound_Dg).
  exact (le_trans poincare (@ler_wpM2l R (2*r) r_nonnegative _ _ gradient_bound)).
pose a x := N l (g x).
pose b x := N l (u x-g x).
have lp_u := sobolev_u.2.2.1.
have lp_a := sobolev_g.2.2.1.
have lp_b := trace.1.2.2.1.
have lp_sum := @total_scalar_lp_add R X (mu r) (is_mu r) (2:R)%:E a b lp_a lp_b.
have compare : norm r (fun x => N l (u x)) <= norm r (fun x => a x+b x).
  apply: (@finite_total_scalar_lp_norm_order R X (mu r) (is_mu r) (2:R)%:E _ _ lp_u lp_sum)=> x.
  have a0 := inner_norm_nonnegative (IP l) (g x).
  have b0 := inner_norm_nonnegative (IP l) (u x-g x).
  rewrite (ger0_norm (inner_norm_nonnegative (IP l) _)) (ger0_norm (addr_ge0 a0 b0)).
  by have h := inner_norm_triangle (IP l) (g x) (u x-g x); rewrite addrC subrK in h.
have triangle := @function_seminorm_triangle R X (L r) (norm r)
  (@finite_total_scalar_lp_norm_laws R X (mu r) (is_mu r) (2:R)%:E) a b lp_a lp_b.
have full_bound : norm r (fun x => N l (u x)) <=
    ((1+6*Num.sqrt (k%:R:R))*Lambda*r)*Num.sqrt volume.
  apply: le_trans compare _; apply: le_trans triangle _.
  apply: (le_trans (lerD bound_g difference_bound)).
  have equal : Lambda*r*Num.sqrt volume+(2*r)*(3*(Num.sqrt (k%:R:R)*Lambda*Num.sqrt volume)) =
      ((1+6*Num.sqrt (k%:R:R))*Lambda*r)*Num.sqrt volume by ring.
  by rewrite equal.
have r_small : 2*s <= r by move: s0; lra.
have metric_ball t : B t = [set z : X | N k (z-(0:X)) < t].
  by apply/seteqP; split=> z; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have [lp_local local_norm] : L (2*s) (fun x => N l (u x)) /\
      norm (2*s) (fun x => N l (u x)) <= norm r (fun x => N l (u x)).
  move: lp_u; rewrite !(metric_ball _)=> lp_ball.
  exact: (@gt_ball_lp_restriction R k (0:X) 2 (2*s) r (fun x => N l (u x)) (ler1n R 2) r_small lp_ball).
have a0 : 0 <= volume.
  exact: (fine_ge0 (measure_nonnegative (@euclidean_lebesgue_is_measure R k) _)).
have bound0 : 0 <= (1+6*Num.sqrt (k%:R:R))*Lambda*r*Num.sqrt volume.
  have root0 : 0 <= Num.sqrt (k%:R:R) := sqrtr_ge0 _.
  have factor0 : 0 <= 1+6*Num.sqrt (k%:R:R) := addr_ge0 ler01 (mulr_ge0 (ler0n R 6) root0).
  exact: mulr_ge0 (mulr_ge0 (mulr_ge0 factor0 Lambda0) (ltW r0)) (sqrtr_ge0 volume).
have local0 : 0 <= norm (2*s) (fun x => N l (u x)).
  exact: (function_seminorm_nonnegative (@finite_total_scalar_lp_norm_laws R X (mu (2*s)) (is_mu (2*s)) (2:R)%:E) lp_local).
have square_bound : (norm (2*s) (fun x => N l (u x)))^+2 <=
    ((1+6*Num.sqrt (k%:R:R))*Lambda*r)^+2 * volume.
  rewrite -(sqr_sqrtr a0) -exprMn (ler_sqr local0 bound0).
  exact: le_trans local_norm full_bound.
have anchor := @mk2_9_12_comparison_anchor_from_energy R k l u s Lambda _ k0 s0 Lambda0
  (@mk2_9_12_lp_squared_integral R k (2*s) _ lp_local) square_bound.
exact: (@mk2_9_12_comparison_pinning R k l u s Lambda cstar s0 Lambda0 cp_star small u_lip anchor).
Qed.

Theorem mk2_9_12_comparison_pinning_from_energy_comparison (u g : E k -> E l)
    (Du Dg : E k -> H) (dG : H -> Hom H R^o) :
  (0 < k)%N -> 0 < s -> 0 <= Lambda -> cp <= cstar -> cstar*Lambda <= 1/16 ->
  g 0 = 0 -> (forall x y, N l (g x-g y) <= Lambda*N k (x-y)) ->
  @mk2_6_2_vector_w1p R k l (B r) hB 2 g Dg ->
  @mk2_6_2_vector_w1p R k l (B r) hB 2 u Du ->
  @mk2_6_16_vector_w1p_zero_trace R k l (B r) hB 2 (fun x => u x-g x) (fun x => Du x-Dg x) ->
  measure_almost_everywhere (mu r) [set x : X | has_norm_differential (N k) (N l) setT g x (Dg x)] ->
  dG 0 = 0 ->
  (forall (w : E k -> E l) (Dw : E k -> H),
    @mk2_6_2_vector_w1p R k l (B r) hB 2 w Dw ->
    @mk2_6_2_L_action R k l (B r) hB (B r) dG Dw 0 ->
    norm r (fun x => NH (Du x-Dg x)) <= 3*norm r (fun x => NH (Dg x-Dw x))) ->
  (forall x y, N k x <= 4*s -> N k y <= 4*s -> N l (u x-u y) <= Lambda*N k (x-y)) ->
  forall x, N k x <= 4*s -> N l (u x) <= cp*Lambda*s /\ cp*Lambda*s <= s/16.
Proof.
move=> k0 s0 Lambda0 cp_star small centred g_lip sobolev_g sobolev_u trace differential at_zero comparison.
have energy := @mk2_7_6_dirichlet_zero_comparison R k l (B r) hB Du Dg dG at_zero comparison.
exact (@mk2_9_12_comparison_pinning_from_trace u g Du Dg
  k0 s0 Lambda0 cp_star small centred g_lip sobolev_g sobolev_u trace differential energy).
Qed.

End DecaySolutionPinningFromTrace.
