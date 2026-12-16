(** MK2, Lemma 6.14, p. 21. The quadratic remainder estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerNormInequalities InnerMetric
  HilbertFormCompactness RealNormUP NormDifferentialUP
  SymmetricForms SymmetricOperatorNormUP SymmetricOperatorNorm EllipticSystemForms
  MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralUniqueness
  RealSubsetIntegralGraph SummableRealFunctionUP SummableRealArithmetic
  VectorDaniellPairingMeasurability Bilinear
  Distributions CurrentMapDifferential EuclideanLebesgueDimensions.

From MK2 Require Import EllipticOperators NegativeNorms.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RemainderEstimate.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation B := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation opnorm A :=
  (@symmetric_operator_norm R H R^o N hN.1 (fun t : R^o => `|t|) 2 A).

Variables (U : set X) (A : X -> B) (Du Dv Dw : X -> H).
Local Notation eu x := (Du x - Dw x).
Local Notation ev x := (Dv x - Dw x).

(** The quadratic error estimate for one test in Lemma 6.14, p. 21.
    The two squared gradient integrals are the L² error terms. *)
Lemma mk2_6_14_remainder_test_bound (Z : X -> H) (L e u v : R) :
  0 <= L ->
  (forall x, U x -> N (Z x) <= 1) ->
  (forall x, U x -> (opnorm (A x) <= (L * (N (ev x) + N (eu x)) / 2)%:E)%E) ->
  is_elliptic_gradient_square U (fun x => eu x) u ->
  is_elliptic_gradient_square U (fun x => ev x) v ->
  is_elliptic_energy U A Z (fun x => Dv x - Du x) e ->
  `|e| <= L * (u + v).
Proof.
move=> hL hZ hA hu hv he.
pose F (x : T) := elliptic_form_value (A x) (Z x) (Dv x - Du x).
pose F0 (x : T) := if pselect (U x) then F x else 0.
pose U0 (x : T) := if pselect (U x) then (N (eu x)) ^+ 2 else 0.
pose V0 (x : T) := if pselect (U x) then (N (ev x)) ^+ 2 else 0.
have he0 : is_measure_integral Leb (real_total_integrand F0) e%:E.
  apply: (@real_subset_integral_total R T Leb U F F0 e%:E _ _).1 he;
    by move=> x hx; rewrite /F0; case: pselect.
have hu0 : is_measure_integral Leb (real_total_integrand U0) u%:E.
  apply: (@real_subset_integral_total R T Leb U (fun x => (N (eu x))^+2) U0 u%:E _ _).1 hu;
    by move=> x hx; rewrite /U0; case: pselect.
have hv0 : is_measure_integral Leb (real_total_integrand V0) v%:E.
  apply: (@real_subset_integral_total R T Leb U (fun x => (N (ev x))^+2) V0 v%:E _ _).1 hv;
    by move=> x hx; rewrite /V0; case: pselect.
have hMaj := real_total_integral_scale hLeb L (real_total_integral_add hLeb hu0 hv0).
have hBound x : `|F0 x| <= L * (U0 x + V0 x).
  rewrite /F0 /U0 /V0; case: pselect=> hx; last by rewrite addr0 mulr0 normr0.
  have hU0 := inner_norm_nonnegative hH (eu x).
  have hV0 := inner_norm_nonnegative hH (ev x).
  have hDiff : N (Dv x - Du x) <= N (ev x) + N (eu x).
    have -> : Dv x - Du x = ev x - eu x by rewrite opprB addrA subrK.
    by rewrite -[N (eu x)](inner_normN hH); exact: inner_norm_triangle.
  have hA0 : 0 <= L * (N (ev x) + N (eu x)) / 2.
    apply: mulr_ge0; [exact: mulr_ge0 hL (addr_ge0 hV0 hU0) | by rewrite invr_ge0 ler0n].
  have hVal := @elliptic_form_value_bound R H N hN (A x) _ (hA x hx)
    (Z x) (Dv x - Du x).
  apply: le_trans hVal _.
  have hb : (L * (N (ev x) + N (eu x)) / 2) * N (Z x) <=
      L * (N (ev x) + N (eu x)) / 2 by rewrite -[X in _ <= X]mulr1; exact: (ler_wpM2l hA0 (hZ x hx)).
  apply: le_trans (ler_wpM2r (inner_norm_nonnegative hH _) hb) _.
  apply: le_trans (ler_wpM2l hA0 hDiff) _.
  have hSquare : (N (ev x) + N (eu x)) ^+ 2 <=
      2 * ((N (eu x)) ^+ 2 + (N (ev x)) ^+ 2).
    have h := sqr_ge0 (N (ev x) - N (eu x)).
    nra.
  have hHalf : (2:R) != 0 by rewrite pnatr_eq0.
  have hFactor : L * (N (ev x) + N (eu x)) / 2 * (N (ev x) + N (eu x)) =
      (L / 2) * (N (ev x) + N (eu x)) ^+ 2.
    rewrite expr2; ring.
  have hL2 : 0 <= L / 2 by rewrite divr_ge0.
  rewrite hFactor; apply: le_trans (ler_wpM2l hL2 hSquare) _.
  rewrite mulrA -[L / 2 * 2]mulrA mulVf // mulr1.
  exact: lexx.
have [r [hr hAbs]] := real_total_dominated_integral hLeb he0.1 hMaj hBound.
by rewrite (EFin_inj (measure_integral_unique he0 hr)).
Qed.

Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation val := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation unit theta := (@mk2_6_6_test_norm R m k U hU 0 +oo theta <= 1)%E.
Local Notation neg S := (@mk2_6_6_negative_norm R m k U hU 0 +oo S).

(** The distribution estimate for the remainder in Lemma 6.14, p. 21.
    The two squared gradient integrals bound the remainder uniformly
    on the negative norm’s unit tests. *)
Theorem mk2_6_14_remainder_negative_norm (L u v : R) (TA S : DD) :
  0 <= L ->
  (forall x, U x -> (opnorm (A x) <= (L * (N (ev x) + N (eu x)) / 2)%:E)%E) ->
  is_elliptic_gradient_square U (fun x => eu x) u ->
  is_elliptic_gradient_square U (fun x => ev x) v ->
  @mk2_6_2_T_action R m k U hU U A (fun x => Dv x - Du x) TA ->
  (neg (S - TA) <= neg S + (L * (u + v))%:E)%E.
Proof.
move=> hL hA hu hv hTA.
apply/ereal_supP=> _ [theta htheta <-].
have he := hTA theta.
rewrite /mk2_6_2_T_action setIid in he.
have hBound := mk2_6_14_remainder_test_bound hL (@mk2_6_6_unit_test_gradient R m k U hU theta htheta) hA hu hv he.
have hEval : ((val S theta)%:E <= neg S)%E.
  by apply: ereal_sup_ubound; exists theta.
apply: le_trans (_ : ((val S theta)%:E + (L * (u + v))%:E <= _)%E).
  rewrite -EFinD lee_fin (linearB (hom_as_linear val)) (linB (hom_eval_linear theta)).
  rewrite lerD2l.
  exact: le_trans (ler_norm _) hBound.
exact: leeD hEval (lexx _).
Qed.
(** The conclusion of 6.14 from the adjoint estimate of 6.11.
    Here [TB] is the operator with the Hessian frozen at the
    comparison gradient, identified by the linearisation in (4).
    Multiplying out the common radius factors gives this form. *)
Theorem mk2_6_14_comparison_from_adjoint (L u v r Gamma d : R) (TA TB S : DD) :
  0 <= L -> 0 < r -> 0 <= Gamma ->
  (forall x, U x -> (opnorm (A x) <= (L * (N (ev x) + N (eu x)) / 2)%:E)%E) ->
  is_elliptic_gradient_square U (fun x => eu x) u ->
  is_elliptic_gradient_square U (fun x => ev x) v ->
  @mk2_6_2_T_action R m k U hU U A (fun x => Dv x - Du x) TA ->
  S - TA = TB ->
  (d%:E <= (Gamma*r)%:E * neg TB)%E ->
  (d%:E <= (Gamma*r)%:E * (neg S + (L * (u + v))%:E))%E.
Proof.
move=> hL hr hGamma hA hu hv hTA <- hAdjoint.
apply: le_trans hAdjoint _.
have hG : (0 <= (Gamma*r)%:E)%E by rewrite lee_fin mulr_ge0 // ltW.
have hRemainder := @mk2_6_14_remainder_negative_norm L u v TA S hL hA hu hv hTA.
have h0 := @mk2_6_6_negative_norm_nonnegative R m k U hU 0 +oo (S-TA) (leey _).
exact: lee_pmul hG h0 (lexx _) hRemainder.
Qed.
End RemainderEstimate.
