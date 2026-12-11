(** Federer (1969), 4.1.31, p. 389:
    a connected submanifold has at most
    two orienting fields. Compare their
    norm-distance, which takes only the
    values zero and two, and use
    the preceding connected local-constancy law. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import RealMetricBackground
  ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  MetricProductBackground TopologicalProductMaps NormMetricContinuity
  NormMetricSubtractContinuity InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading ExteriorNorm
  AssociatedSubspace CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm
  SubmanifoldOrientationUP SubmanifoldOrientationBasic ConnectedTwoValuedRealFunction
  ConnectedSetType.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section ConnectedOrientation.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].

(** Source for [submanifold_connected_orienting_fields]:
    "in case B is connected there
    exist at most two m vectorfields
    orienting B", 4.1.31, p. 389.
    The empty submanifold is included;
    fields are equal on their original
    domain B. No chosen reference chart,
    path connectedness or compactness is
    required. *)
Theorem submanifold_connected_orienting_fields (zeta eta : BT -> VT) :
  @is_submanifold_orienting_field R h2 n m B zeta ->
  @is_submanifold_orienting_field R h2 n m B eta ->
  connected (@setT BT) ->
  eta = zeta \/ eta = (fun b => -zeta b).
Proof.
move=> hZeta hEta hConnected.
pose d (b : BT) : real_line_metric R := VN (eta b-zeta b).
pose P := metric_product VT VT.
pose pair (b : BT) : P := (eta b,zeta b).
have hPair : continuous pair := topological_pair_continuous
  (submanifold_orienting_continuous hEta)
  (submanifold_orienting_continuous hZeta).
have hDifference : continuous (fun b : BT => (eta b-zeta b : VT)).
  move=> b.
  exact: (@continuous_comp BT P VT pair (fun p : P => p.1-p.2) b
    (hPair b) (@real_norm_metric_subtract_continuous R V VN hVN (pair b))).
have hD : continuous d.
  move=> b.
  exact: (@continuous_comp BT VT (real_line_metric R)
    (fun b : BT => eta b-zeta b) (fun v : VT => VN v) b
    (hDifference b) (@real_norm_metric_norm_continuous R V VN hVN _)).
have hUnit b : VN (zeta b) = 1.
  rewrite (@current_simple_vector_euclidean_norm R h2 n m (zeta b)
    (fun _ => submanifold_orienting_simple hZeta b)).
  exact: submanifold_orienting_unit hZeta b.
have hRange b : d b = 0 \/ d b = 2.
  have [hSame|hOpposite] := submanifold_orienting_pointwise_sign hZeta hEta b.
  - left; rewrite /d hSame subrr; exact: real_seminorm_zero hVN.1.
  - right.
    have hValue : eta b-zeta b = (-2)*:zeta b.
      by rewrite hOpposite scaleNr scaler_nat mulr2n opprD.
    rewrite /d hValue (real_seminorm_scale hVN.1) hUnit mulr1.
    by rewrite normrN ger0_norm // ler0n.
have hDifferent : (0 : R) != 2 by rewrite eq_sym pnatr_eq0.
have hConstant := @connected_two_valued_real_function R BT d 0 2
  hDifferent hD hRange hConnected.
case: (pselect (exists b : BT, True)) => [[b _]|hEmpty].
- case: (hRange b) => hB.
  + left; apply: funext => c.
    have hZero : VN (eta c-zeta c) = 0 := eq_trans (hConstant b c) hB.
    have hEqual : eta c-zeta c = 0 := hVN.2 _ hZero.
    exact: (subr0_eq hEqual).
  + right; apply: funext => c.
    have [hSame|hOpposite] := submanifold_orienting_pointwise_sign hZeta hEta c;
      last exact hOpposite.
    have hZero : d c = 0.
      rewrite /d hSame subrr; exact: real_seminorm_zero hVN.1.
    have hImpossible : (0 : R) = 2 :=
      eq_trans (esym hZero) (eq_trans (hConstant b c) hB).
    by move: hImpossible; move/eqP; rewrite (negbTE hDifferent).
- left; apply: funext => b; exfalso; apply: hEmpty; by exists b.
Qed.

(** Source for [submanifold_orientations_at_most_two]:
    the original ambient-set formulation of
    the connected assertion in 4.1.31,
    p. 389. Connectedness is assumed
    for B itself in Euclidean space. *)
Theorem submanifold_orientations_at_most_two (zeta eta : BT -> VT) :
  @is_submanifold_orienting_field R h2 n m B zeta ->
  @is_submanifold_orienting_field R h2 n m B eta ->
  @connected XT B ->
  eta = zeta \/ eta = (fun b => -zeta b).
Proof.
move=> hZeta hEta hB.
exact: submanifold_connected_orienting_fields hZeta hEta (connected_set_type hB).
Qed.
End ConnectedOrientation.
