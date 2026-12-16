(** Kolasiński, Lemma 9.14. The L2 triangle inequality for
    the nonnegative tilt magnitudes, written as square roots
    of the finite integrals in the manuscript. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring lra.
From Federer Require Import MeasureUP MeasureIntegralUP SummableRealFunctionUP MeasurableFunctionUP
  MeasureBasic MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic MeasureIntegralComparison
  MeasureUpperIntegralMonotone PartialExtendedOrderLoci FiniteMeasureBoundedNorm SummableRealArithmetic
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpNormLaws TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP NormMetric RealNormUP RealPowerHalfNatural.
From MK2 Require Import HeightFiniteSquareLp DecayExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonTiltNorms.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Local Notation measured f :=
  (@is_measure_measurable_function R X (real_norm_metric_space (@scalar_absolute_value_norm R))
    mu (total_scalar_function f)).
Local Notation integral f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation order_two := ((2:R)%:E).
Local Notation ltwo f := (finite_total_scalar_lp_norm mu order_two f).

Theorem mk2_9_14_tilt_square_root_triangle (f g h : X -> R) (a b c : R) :
  is_measure mu -> (forall x, 0 <= f x) -> (forall x, 0 <= g x) -> (forall x, 0 <= h x) ->
  measured f -> measured g -> measured h ->
  integral (fun x => (f x)^+2) a -> integral (fun x => (g x)^+2) b -> integral (fun x => (h x)^+2) c ->
  (forall x, f x <= g x+h x) ->
  Num.sqrt a <= Num.sqrt b+Num.sqrt c.
Proof.
move=> measure_mu f0 g0 h0 meas_f meas_g meas_h I_f I_g I_h upper.
have [lp_f norm_f] := @mk2_height_square_integral_lp R X mu f a measure_mu f0 meas_f I_f.
have [lp_g norm_g] := @mk2_height_square_integral_lp R X mu g b measure_mu g0 meas_g I_g.
have [lp_h norm_h] := @mk2_height_square_integral_lp R X mu h c measure_mu h0 meas_h I_h.
have lp_sum := @total_scalar_lp_add R X mu measure_mu order_two g h lp_g lp_h.
have bound : ltwo f <= ltwo (fun x => g x+h x).
  apply: (@finite_total_scalar_lp_norm_order R X mu measure_mu order_two f _ lp_f lp_sum)=> x.
  by rewrite (ger0_norm (f0 x)) (ger0_norm (addr_ge0 (g0 x) (h0 x))); exact: upper x.
have triangle := function_seminorm_triangle
  (@finite_total_scalar_lp_norm_laws R X mu measure_mu order_two) lp_g lp_h.
by rewrite -norm_f -norm_g -norm_h; exact: le_trans bound triangle.
Qed.

Theorem mk2_9_14_tilt_square_root_triangle_bounded (f g h : X -> R) (a b c mass L : R) :
  is_measure mu -> mu setT = mass%:E -> 0 <= L ->
  (forall x, 0 <= f x) -> (forall x, 0 <= g x) -> (forall x, 0 <= h x <= L) ->
  measured f -> measured g -> measured h ->
  integral (fun x => (f x)^+2) a -> integral (fun x => (g x)^+2) b -> integral (fun x => (h x)^+2) c ->
  (forall x, f x <= g x+h x) ->
  Num.sqrt a <= Num.sqrt b+L*Num.sqrt mass.
Proof.
move=> measure_mu total L0 f0 g0 h_range meas_f meas_g meas_h I_f I_g I_h upper.
have h0 x := (andP (h_range x)).1.
have mass0 : 0 <= mass.
  by move: (measure_nonnegative measure_mu setT); rewrite total lee_fin.
have Iconst := @finite_measure_constant_integral R X mu measure_mu mass (L^+2) total.
have order : measure_almost_everywhere mu (partial_extended_le_locus
    (real_total_integrand (fun x => (h x)^+2))
    (partial_function_total (fun _ : X => (L^+2)%:E))).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu)).
  move=> x _; exists ((h x)^+2)%:E, (L^+2)%:E; split.
  - exact/real_total_integrand_graph.
  split; first reflexivity.
  by rewrite lee_fin (ler_sqr (h0 x) L0); exact: (andP (h_range x)).2.
have c_bound := @measure_integral_monotone R X mu measure_mu _ _ _ _ I_h Iconst order.
rewrite lee_fin in c_bound.
have root_bound : Num.sqrt c <= L*Num.sqrt mass.
  have root_le : Num.sqrt c <= Num.sqrt (L^+2*mass).
    by rewrite ler_sqrt ?mulr_ge0 ?sqr_ge0.
  move: root_le.
  by rewrite sqrtrM ?sqr_ge0 // sqrtr_sqr (ger0_norm L0).
have bound := mk2_9_14_tilt_square_root_triangle measure_mu f0 g0 h0 meas_f meas_g meas_h
  I_f I_g I_h upper.
exact: le_trans bound (lerD (lexx _) root_bound).
Qed.

Theorem mk2_9_14_tilt_triangle_normalised (k : nat) (r C L : R)
    (f g h : X -> R) (a b c mass : R) :
  is_measure mu -> mu setT = mass%:E -> 0 <= mass <= C*(4*r)^+k ->
  0 < r -> 0 <= C -> 0 <= L -> 0 <= a -> 0 <= b ->
  (forall x, 0 <= f x) -> (forall x, 0 <= g x) -> (forall x, 0 <= h x <= L) ->
  measured f -> measured g -> measured h ->
  integral (fun x => (f x)^+2) a -> integral (fun x => (g x)^+2) b -> integral (fun x => (h x)^+2) c ->
  (forall x, f x <= g x+h x) ->
  fine (mk2_9_8_normalised_excess r k a%:E) <=
  fine (mk2_9_8_normalised_excess r k b%:E)+(2:R)^+k*Num.sqrt C*L.
Proof.
move=> measure_mu total /andP[_ mass_upper] r0 C0 L0 a0 b0 f0 g0 h_range
  meas_f meas_g meas_h I_f I_g I_h upper.
have triangle := mk2_9_14_tilt_square_root_triangle_bounded measure_mu total L0 f0 g0 h_range
  meas_f meas_g meas_h I_f I_g I_h upper.
pose psi := fine (mk2_9_8_normalised_excess r k a%:E).
pose tau := fine (mk2_9_8_normalised_excess r k b%:E).
have finite_a : (0 <= a%:E < +oo)%E by rewrite lee_fin a0 ltry.
have finite_b : (0 <= b%:E < +oo)%E by rewrite lee_fin b0 ltry.
have [psi0 [_ square_a]] := @mk2_9_8_normalised_excess_square R r k _ r0 finite_a.
have [tau0 [_ square_b]] := @mk2_9_8_normalised_excess_square R r k _ r0 finite_b.
rewrite -/psi in psi0 square_a; rewrite -/tau in tau0 square_b.
pose d := (Num.sqrt r)^+k.
have d0 : 0 < d by rewrite /d exprn_gt0 ?sqrtr_gt0.
rewrite real_power_half_natural // -/d in square_a square_b.
have root_a : Num.sqrt a = d*psi.
  apply: trans_eq (congr1 Num.sqrt (EFin_inj square_a)) _.
  by rewrite sqrtr_sqr (ger0_norm (mulr_ge0 (ltW d0) psi0)).
have root_b : Num.sqrt b = d*tau.
  apply: trans_eq (congr1 Num.sqrt (EFin_inj square_b)) _.
  by rewrite sqrtr_sqr (ger0_norm (mulr_ge0 (ltW d0) tau0)).
have volume : Num.sqrt (C*(4*r)^+k) = d*((2:R)^+k*Num.sqrt C).
  have root_four : Num.sqrt (4:R) = 2.
    have square : (4:R) = (2:R)^+2 by rewrite expr2 -natrM.
    by rewrite square sqrtr_sqr ger0_norm ?ler0n.
  have root_power (j : nat) x : 0 <= x -> Num.sqrt (x^+j) = (Num.sqrt x)^+j.
    move=> x0; elim: j=> [|j IH]; first by rewrite !expr0 sqrtr1.
    by rewrite !exprS sqrtrM // IH.
  rewrite sqrtrM // root_power ?mulr_ge0 ?ler0n ?ltW // sqrtrM ?ler0n // root_four exprMn -/d.
  ring.
have mass_root : Num.sqrt mass <= Num.sqrt (C*(4*r)^+k).
  have volume0 := mulr_ge0 C0 (exprn_ge0 k (mulr_ge0 (ler0n R 4) (ltW r0))).
  by rewrite (@ler_sqrt R _ _ volume0).
rewrite volume in mass_root.
rewrite root_a root_b in triangle.
have excess := le_trans triangle (lerD (lexx _) (ler_wpM2l L0 mass_root)).
have scale : d*tau+L*(d*((2:R)^+k*Num.sqrt C)) = d*(tau+(2:R)^+k*Num.sqrt C*L) by ring.
by move: excess; rewrite scale (ler_pM2l d0).
Qed.

Theorem mk2_9_14_squared_geometric_tilt_bound (f g h : X -> R) (a b c : R) :
  is_measure mu -> 0 <= a -> 0 <= b -> 0 <= c ->
  (forall z, 0 <= f z) -> (forall z, 0 <= g z) -> (forall z, 0 <= h z) ->
  integral (fun z => (f z)^+2) a -> integral (fun z => (g z)^+2) b -> integral (fun z => (h z)^+2) c ->
  (forall z, f z <= g z+h z) ->
  Num.sqrt a <= Num.sqrt (2:R)*(Num.sqrt b+Num.sqrt c).
Proof.
move=> measure_mu a0 b0 c0 f0 g0 h0 I_f I_g I_h upper.
have I_g2 := @real_total_integral_scale R X mu measure_mu (fun z => (g z)^+2) b 2 I_g.
have I_h2 := @real_total_integral_scale R X mu measure_mu (fun z => (h z)^+2) c 2 I_h.
have I_sum := real_total_integral_add measure_mu I_g2 I_h2.
have ae : measure_almost_everywhere mu (partial_extended_le_locus
    (real_total_integrand (fun z => (f z)^+2)) (real_total_integrand (fun z => 2*(g z)^+2+2*(h z)^+2))).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu)).
  move=> z _; exists ((f z)^+2)%:E, (2*(g z)^+2+2*(h z)^+2)%:E.
  split; first exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin.
  have square := @lerXn2r R 2%N _ _ (f0 z) (addr_ge0 (g0 z) (h0 z)) (upper z).
  have error := sqr_ge0 (g z-h z).
  nra.
have energy := @measure_integral_monotone R X mu measure_mu _ _ _ _ I_f I_sum ae.
rewrite lee_fin -mulrDr in energy.
have h0_sum := addr_ge0 b0 c0.
have d0 : 0 <= 2*(b+c) := mulr_ge0 (ler0n R 2) h0_sum.
have first : Num.sqrt a <= Num.sqrt (2*(b+c)) by rewrite (@ler_sqrt R _ _ d0).
have sum_roots : Num.sqrt (b+c) <= Num.sqrt b+Num.sqrt c.
  have rb := sqrtr_ge0 b.
  have rc := sqrtr_ge0 c.
  rewrite -(ler_sqr (sqrtr_ge0 _) (addr_ge0 rb rc)) (sqr_sqrtr h0_sum).
  have hb := sqr_sqrtr b0.
  have hc := sqr_sqrtr c0.
  have product := mulr_ge0 rb rc.
  nra.
have factor := @sqrtrM R 2 (b+c) (ler0n R 2).
rewrite factor in first.
exact: le_trans first (ler_wpM2l (sqrtr_ge0 _) sum_roots).
Qed.

End ComparisonTiltNorms.

(** The numerical conversion to the constant chosen in Remark 9.2. *)
Lemma mk2_9_14_tilt_constant (R : realType) (k : nat) (C Delta epsilon psi tau L : R) :
  tau <= epsilon -> L <= Delta*epsilon ->
  psi <= tau+(2:R)^+k*Num.sqrt C*L ->
  psi <= (1+(2:R)^+k*Num.sqrt C*Delta)*epsilon.
Proof.
move=> tau_bound L_bound size.
have factor := mulr_ge0 (exprn_ge0 k (ler0n R 2)) (sqrtr_ge0 C).
apply: le_trans size (le_trans (lerD tau_bound (ler_wpM2l factor L_bound)) _).
by rewrite mulrDl mul1r mulrA.
Qed.
