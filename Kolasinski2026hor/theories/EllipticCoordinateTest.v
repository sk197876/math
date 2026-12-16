(** MK2, Remark 6.4, p. 16. Testing the distribution in one
    target coordinate uses the scalar compact test times the fixed
    coordinate vector. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm HilbertFormCompactness RealNormUP NormMetric
  LocalUniquenessExample NormDifferentialUP NormRegularity NormSmoothPostcompose
  Distributions SmoothCompactSet SmoothTestSpaces SmoothFunctionSupport SmoothTestRealisation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateTest.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation basis := (@coordinate_basis R k).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation ST := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation sv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation VT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation vv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation hV := (@distribution_smooth_laws R X Y NX NY GX GY U hU).

Lemma mk2_6_4_coordinate_test (phi : ST) (j : 'I_k) :
  exists theta : VT, forall x, U x -> vv theta x = sv phi x *: basis j.
Proof.
pose L0 (a : R^o) : Y := a *: basis j.
have hL0 : linear L0.
  by move=> a b c; rewrite /L0 scalerDl scalerA.
pose L := @HomMap R R^o Y L0 (introT (asboolP _) hL0).
have hL : norm_bounded_linear NS NY L.
  exists (NY (basis j)); split; first exact: (real_seminorm_nonnegative GY.1 (basis j)).
  move=> a; change (NY (a *: basis j) <= NY (basis j) * `|a|).
  by rewrite (real_seminorm_scale GY.1) mulrC.
have [K hK] := smooth_test_support_bound hS phi.
have hOff x : ~ smooth_compact_carrier K x -> L (sv phi x) = 0.
  move=> hx.
  have hPhi := (smooth_function_compact_support_iff hS K
    (smooth_test_inclusion hS phi)).1 hK x hx.
  change (sv phi x = 0) in hPhi.
  by change (sv phi x *: basis j = 0); rewrite hPhi scale0r.
have hClass : norm_class_all_orders GX GS U (sv phi).
  by move=> q; exact: smooth_test_value_smooth hS phi q.
have hSmooth := @norm_smooth_postcompose R X R^o Y NX NS NY GX GS GY U (sv phi) L hL hClass.
have [theta hTheta] := smooth_test_realisation hV hSmooth hOff.
by exists theta.
Qed.
End CoordinateTest.
