(** OpenAI (2026), Lemma 6.1. A comparison at the points of contact. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WitnessTangent.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_witness_order]: blueprint pk:witnesses,
    eq:pk:time-identity. The argument of F increases when
    the mass decreases. The tangent inequality for the
    logarithm bounds the increase in the product. *)
Lemma aer_witness_order (F : R -> R) (x y h : R) :
    0 < x <= y -> 0 <= F (h - L y) ->
    (forall z, h - L y <= z ->
      F z-F (h - L y) <= F (h - L y)*(z-(h - L y))) ->
    x* F (h - L x) <= y* F (h - L y).
Proof.
move=> /andP [xp xy] fn inc.
have yp := lt_le_trans xp xy.
have le : L x <= L y by rewrite real_logarithm_order.
have step := inc (h - L x) (ltac:(by lra)).
have lr := real_logarithm_tangent (divr_gt0 yp xp).
rewrite real_logarithm_ratio // in lr.
have lx : x*(L y-L x) <= y-x.
  have hh := ler_wpM2l (ltW xp) lr.
  by rewrite [x*(y/x-1)]mulrBr [x*(y/x)]mulrCA mulfV ?gt_eqF // !mulr1 in hh.
have h1 := ler_wpM2l (ltW xp) step.
have h2 := ler_wpM2r fn lx.
rewrite (_ : h-L x-(h-L y) = L y-L x) in h1; last by ring.
rewrite mulrBr [x*(_*_)]mulrCA [F _*(_*_)]mulrC in h1.
rewrite mulrBl in h2.
by lra.
Qed.

(** Source for [aer_witness_differential]: blueprint pk:witnesses
    and eq:ex:derivatives. Differentiate the product with the
    lower support g in place of the envelope. *)
Lemma aer_witness_differential (Z g F : R -> R) (t d z p : R) :
    0 < g t -> diff g t d -> diff Z t z ->
    diff F (2* t-L (g t)) p ->
    diff (fun u => Z u-g u* F (2* u-L (g u))) t
      (z-((F (2* t-L (g t))-p)* d+2* p* g t)).
Proof.
move=> gp dg dz df.
have da := aer_excess_level_derivative gp dg.
have dm := real_curve_derivative_product dg (real_curve_derivative_compose da df).
have eqn : d* F (2* t-L (g t))+g t*((2-d/g t)* p)
    = (F (2* t-L (g t))-p)* d+2* p* g t.
  rewrite [g t * (_ * p)]mulrA mulrBr [g t * (d/g t)]mulrCA mulfV ?gt_eqF //.
  by ring.
rewrite eqn in dm.
exact (has_real_curve_derivative_subtract dz dm).
Qed.
End WitnessTangent.
