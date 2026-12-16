(** OpenAI (2026), Section 5.4. The integral of the source at a split. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed FlatExponentialPowerBound
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ContactRegularDerivative
  ExcessComparison ExcessPayment ExcessBank ContactPotential RadialDifferentiation.
From Federer Require Import ScalarAbsoluteValueCurve.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.



Section ExcessInitialSplit.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables (u b C : R) (A Z dA f D Y H J : R -> R).
Local Notation path := (fun t => u <= t <= b).
Hypothesis bank : @aer_excess_balance R u b C A Z dA f D Y H J.
Variables (x a B I : R).
Local Notation past := (fun t => u <= t <= x).
Local Notation d := (E (-a)).
Local Notation z := (E x^+2*d).
Local Notation inv0 := ((a^+24)^-1).
Local Notation r := (E x/a^+24).

(** Source for [aer_excess_initial_split_source]: blueprint
    eq:ex:threshold-cells and ex:initialization. Start the
    comparison at the later of the bottom and the small
    fraction of the threshold. On the preceding interval
    use the undifferentiated mass bound. *)
Theorem aer_excess_initial_split_source :
    path x -> 1 <= a -> 2*B <= a -> 0 <= I -> z <= B*I ->
    (forall t, past t -> A t <= E t^+2*d) ->
    (forall t, past t -> r <= E t -> f t <= E t^+2*(inv0*d)) ->
    Z x <= (a^+20)^-1*I.
Proof.
move=> /andP[ux xb] a1 wide inn low mass gain.
have ap := lt_le_trans ltr01 a1.
have sp := real_exponential_positive laws x.
have dp := real_exponential_positive laws (-a).
have pos := exprn_gt0 24 ap.
have rp := divr_gt0 sp pos.
have zn := ltW (mulr_gt0 (exprn_gt0 2 sp) dp).
have prior t (pt : past t) : path t := introT andP
  (conj (andP pt).1 (le_trans (andP pt).2 xb)).
have vn : 0 <= inv0 by rewrite invr_ge0 (ltW pos).
have small : inv0 <= 1 by rewrite invf_le1 //; exact (exprn_ege1 24 a1).
have rx : r <= E x := ler_piMr (ltW sp) small.
have yx : L r <= x by rewrite -real_exponential_order
  (real_exponential_logarithm laws rp).
pose y := Num.max u (L r).
have uy : u <= y by rewrite /y le_max lexx.
have last : y <= x by rewrite /y ge_max ux yx.
have first : Z y <= inv0*z.
  rewrite /y; case: (lerP u (L r))=> h.
  - have pt := introT andP (conj h yx).
    apply: (le_trans (andP (aer_excess_balance_order bank (prior _ pt))).2).
    apply: (le_trans (mass _ pt)).
    rewrite (real_exponential_logarithm laws rp) exprMn
      (mulrC (E x^+2) (inv0^+2)) (mulrA inv0 (E x^+2) d).
    apply: (ler_wpM2r (ltW dp)); apply: (ler_wpM2r (sqr_ge0 _)).
    by rewrite expr2; exact (ler_piMr vn small).
  by rewrite (aer_excess_balance_start bank).1;
    exact (mulr_ge0 vn zn).
pose P t := inv0*z+(inv0*d)*E (2*t).
pose dP t := (inv0*d)*(2*E (2*t)).
have high : Z x <= P x.
  have room t (it : y <= t <= x) : past t := introT andP
    (conj (le_trans uy (andP it).1) (andP it).2).
  have start : Z y <= P y.
    apply: (le_trans first); rewrite /P lerDl.
    exact (mulr_ge0 (mulr_ge0 vn (ltW dp)) (ltW (real_exponential_positive laws _))).
  have der t : diff P t (dP t).
    have main := aer_contact_derivative_add
      (@aer_contact_constant_derivative R (inv0*z) t)
      (real_curve_derivative_scale (inv0*d) (aer_inward_exponential_derivative 2 t)).
    by rewrite add0r in main.
  apply: (@aer_excess_bank R y x P Z dP f last start (fun t _ => der t)
    (fun t it => aer_excess_balance_second bank (prior _ (room _ it)))).
  move=> t /andP[yt tx].
  have at0 : r <= E t.
    rewrite -{1}(real_exponential_logarithm laws rp) real_exponential_order.
    by apply: (le_trans _ yt); rewrite /y le_max lexx orbT.
  apply: (le_trans (gain _ (room _ (introT andP (conj yt (ltW tx)))) at0)).
  rewrite /dP real_exponential_natural_multiple mulrC.
  exact (ler_wpM2l (mulr_ge0 vn (ltW dp)) (ler_peMl (sqr_ge0 _) (ler1n R 2))).
have eqn : P x = inv0*(2*z) by rewrite /P real_exponential_natural_multiple; ring.
rewrite eqn in high.
apply: (le_trans high).
have paid : 2*z <= a*I.
  apply: (le_trans (ler_wpM2l (ler0n R 2) low)).
  by rewrite mulrA; exact (ler_wpM2r inn wide).
apply: (le_trans (ler_wpM2l vn paid)).
rewrite mulrA [inv0*a]mulrC [a^+24]exprS invfM mulrA mulfV ?gt_eqF // mul1r.
apply: (ler_wpM2r inn).
by rewrite (lef_pV2 (exprn_gt0 23 ap) (exprn_gt0 20 ap));
  exact (ler_weXn2l a1 (isT : (20 <= 23)%N)).
Qed.
End ExcessInitialSplit.
