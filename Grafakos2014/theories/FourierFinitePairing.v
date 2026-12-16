(** Grafakos (2014), Theorem 2.2.14(3), pp. 112–113.
    Finite bilinear combinations of scalar Parseval identities
    for compactly supported smooth real functions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealNormUP NormRegularity HilbertFormCompactness RealMetricBackground
  EuclideanLebesgueDimensions MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic EllipticEnergySums EllipticIntegrationByParts.
From Grafakos2014 Require Import FourierDerivative.
From Grafakos2014 Require Import FourierCompactSmooth.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FourierFinitePairing.
Variables (R : realType) (n : nat) (I : finType).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation N := (inner_norm hX).
Local Notation hN := (inner_norm_real_norm hX).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation TF := (@grafakos_fourier_real_function R n).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Theorem grafakos_2_2_14_finite_bilinear_pairing
    (p : I -> X -> R^o) (A : I -> I -> R) (B : R) :
  0 <= B ->
  (forall i, norm_class_all_orders hN hS setT (p i)) ->
  (forall i x, B < N x -> p i x = 0) ->
  exists c : R,
    Int (fun x : X => \sum_(i : I) \sum_(j : I) A i j*(p i x * p j x)) c /\
    Int (fun x : X => \sum_(i : I) \sum_(j : I)
      A i j*((TF (p i) x).1*(TF (p j) x).1+(TF (p i) x).2*(TF (p j) x).2)) c.
Proof.
move=> hB hP hOff.
have hPair i j := @grafakos_2_2_14_compact_smooth_parseval R n B (p i) (p j)
  hB (hP i) (hP j) (@hOff i) (@hOff j).
have [v hv] := choice (fun t : I*I => hPair t.1 t.2).
pose c i j := v (i,j).
have hc i j := hv (i,j).
have hSum (F : I -> I -> X -> R) :
    (forall i j, Int (F i j) (c i j)) ->
    Int (fun x : X => \sum_(i : I) \sum_(j : I) A i j*F i j x)
      (\sum_(i : I) \sum_(j : I) A i j*c i j).
  move=> hF.
  have hZero := @elliptic_zero_total_integral R T Leb hLeb.
  have hRow i : Int (fun x : X => \sum_(j : I) A i j*F i j x)
      (\sum_(j : I) A i j*c i j).
    have h := @real_total_integral_big R T Leb hLeb I (index_enum I) _ _ hZero
      (fun j => @real_total_integral_scale R T Leb hLeb _ _ (A i j) (hF i j)).
    exact: h.
  have h := @real_total_integral_big R T Leb hLeb I (index_enum I) _ _ hZero hRow.
  exact: h.
exists (\sum_(i : I) \sum_(j : I) A i j*c i j); split.
- exact: hSum _ (fun i j => (hc i j).1).
exact: hSum _ (fun i j => (hc i j).2).
Qed.
End FourierFinitePairing.
