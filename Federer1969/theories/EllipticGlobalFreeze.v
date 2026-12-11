(** Federer (1969), 5.2.3, p. 535: the lower-order term in
    Gårding's inequality is unnecessary when all coefficients
    differ by at most d on the domain. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear SymmetricFormListSlots GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerMetric InnerNorm HilbertFormCompactness RealNormUP
  SymmetricForms SymmetricOperatorNorm CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureIntegralUP SummableRealFunctionUP
  RealSubsetIntegralGraph EllipticSystemForms EllipticEnergyComparison EllipticTestExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GlobalFreeze.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space hX).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Variable A : X -> S_m H R^o 2.
Variable theta : X -> R_n R k.
Local Notation D := (@current_map_differential R m k U theta).
Local Notation D0 := (@current_map_differential R m k setT theta).

(** Source for [elliptic_global_freeze_bound]: the first sharpened
    Gårding inequality of Federer 5.2.3, p. 535. The existence
    of the constant-coefficient energy and the gradient square
    follows from the integrated strong ellipticity hypothesis. *)
Theorem elliptic_global_freeze_bound (b : X) (c d a : R) :
  measure_measurable mu [set x : T | U x] ->
  is_elliptic_system_test U theta ->
  is_strong_ellipticity_bound (A b) c ->
  (forall x, U x ->
    (symmetric_operator_norm hN.1 (fun r : R^o => (`|r|)%R)
      ((A b - A x)%R) <= d%:E)%E) ->
  is_elliptic_energy U A D D a ->
  exists s : R, is_elliptic_gradient_square U D s /\ (c - d) * s <= a.
Proof.
move=> hU hTest [_ hStrong] hOsc hA.
have [hAgree hOff] := elliptic_test_restricted_gradient hTest.
have [e [s [he [hs hLower]]]] := hStrong theta (elliptic_test_whole_extension hTest).
pose u (x : T) := elliptic_form_value (A b) (D x) (D x).
pose v (x : T) := elliptic_form_value (A b) (D0 x) (D0 x).
pose p (x : T) := (N (D x)) ^+ 2.
pose q (x : T) := (N (D0 x)) ^+ 2.
have hEv : is_measure_integral mu (real_total_integrand v) e%:E.
  exact: (@real_subset_integral_total R T mu setT v v e%:E
    (fun _ _ => erefl _) (fun _ h => False_rect _ (h Logic.I))).1 he.
have hGq : is_measure_integral mu (real_total_integrand q) s%:E.
  exact: (@real_subset_integral_total R T mu setT q q s%:E
    (fun _ _ => erefl _) (fun _ h => False_rect _ (h Logic.I))).1 hs.
have hE : is_elliptic_energy U (fun _ => A b) D D e.
  apply: (@real_subset_integral_total R T mu _ u v _ _ _).2 hEv.
  - by move=> x hx; rewrite /u /v hAgree.
  - by move=> x hx; rewrite /v hOff //
      (bil0l (elliptic_form_symmetric_bilinear (A b)).1 (0 : H)).
have hG : is_elliptic_gradient_square U D s.
  apply: (@real_subset_integral_total R T mu _ p q _ _ _).2 hGq.
  - by move=> x hx; rewrite /p /q hAgree.
  - by move=> x hx; rewrite /q hOff // inner_norm0 expr0n.
have hUpper := elliptic_energy_upper_perturbation hU hOsc hA hE hG.
exists s; split; first exact: hG.
nra.
Qed.
End GlobalFreeze.
