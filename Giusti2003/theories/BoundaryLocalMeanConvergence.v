(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    Quadratic convergence on a finite boundary patch gives local L1
    convergence of each scalar field paired with a test derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealNormUP NormMetric HilbertFormCompactness EuclideanLebesgueDimensions MeasureUP
  MeasureRestriction MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  RealTotalCharacteristicBounds RadialHolderExtensionPolar VectorDaniellPairingMeasurability TotalScalarLpUP TotalScalarLpFiniteSeminorm
  RealPower RealPowerNaturalHausdorff SobolevSquareIntegral ExtendedRealOrderLimit RealErrorOrderLimit.
From GT2001 Require Import WeakDerivative SobolevLpWeakClosure PotentialLpHolder.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryLocalMeanConvergence.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable P : set XT.
Local Notation mu := (measure_restrict Leb (P : set E)).
Local Notation hm := (measure_restrict_is_measure hLeb (P : set E)).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation p := (2 : R).
Variable mass : R.
Hypotheses (hMass0 : 0 <= mass) (hMass : mu setT = mass%:E).

Theorem giusti_10_3_square_error_local_lone (u_j : nat -> X -> R) (u : X -> R)
    (major : nat -> X -> R) (a : nat -> R) :
  (forall j, I (major j) (a j)) ->
  (forall j, is_measure_measurable_function mu (total_scalar_function (fun x => u_j j x-u x))) ->
  (forall j, is_measure_measurable_function mu (real_total_integrand (fun x => (u_j j x-u x)^+2))) ->
  (forall j x, (u_j j x-u x)^+2 <= major j x) ->
  Lim a -> @locally_lone_converges R m P u_j u.
Proof.
move=> hA hMeas hSquare hDom hLim.
pose err j x := u_j j x-u x.
pose L j := total_scalar_lp mu p%:E (err j).
pose N j := finite_total_scalar_lp_norm mu p%:E (err j).
have hErr j : L j /\ 0 <= (N j)^+2 <= a j.
  pose v x := (err j x)^+2.
  have hAbs x : `|v x| <= major j x by rewrite /v (ger0_norm (sqr_ge0 _)); exact: hDom j x.
  have [b [hb hB]] := @real_total_dominated_integral R E mu hm v (major j) (a j)
    (hSquare j) (hA j) hAbs.
  have hb0 := @total_integral_nonnegative R E mu v b%:E hm (fun x => sqr_ge0 _) hb.
  rewrite lee_fin in hb0.
  have hPow : I (fun x => real_power `|err j x| p) b.
    have e : (fun x => real_power `|err j x| p) = v.
      by apply: funext=> x; rewrite -[p]/(2%:R) real_power_natural_exponent ?normr_ge0 // -normrX ger0_norm ?sqr_ge0.
    by rewrite e.
  have hp : (1:R) <= p by rewrite ler1n.
  have [hL hN] := @gt_scalar_lp_of_power R E mu hm p (err j) b hp hb0 (hMeas j) hPow.
  split=> //.
  by rewrite /N hN sobolev_square_root_power // sqr_sqrtr // hb0 -(ger0_norm hb0).
have hp : (1:R) < p by rewrite ltr1n.
apply (@gt_7_4_finite_lp_local_lone_limit R m P p mass hp hMass0 hMass u_j u (fun j => (hErr j).1)).
apply: real_error_extended_order_limit=> epsilon hepsilon.
have hE2 : 0 < epsilon^+2 by rewrite exprn_gt0.
have [J hJ] := @extended_finite_order_limit_error R a 0 _ hLim hE2.
exists J=> j hj.
have h0 := (andP (hErr j).2).1.
have hB := (andP (hErr j).2).2.
have ha := le_trans h0 hB.
have h := hJ j hj.
rewrite subr0 (ger0_norm ha) in h.
rewrite subr0 -(ltr_sqr (normr_ge0 _) (ltW hepsilon)) -normrX ger0_norm ?sqr_ge0 //.
exact: le_lt_trans hB h.
Qed.
End BoundaryLocalMeanConvergence.
