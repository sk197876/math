(** Federer 3.1.1, p. 210, and 3.2.7, p. 246. The scalar sine is
    of class one, as is its composition with inversion on the punctured
    line. This gives a class-one chart for the graph in the project's
    counterexample to the ambient comparison in 4.1.31(2), p. 389. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology normedtype.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormDifferentialScalar
  NormDifferentialLocal NormedCurveDerivativeUP NormHigherCurveDerivativeUP
  NormClassOneUP NormClassOneLaws NormRegularity NormRegularityOperations
  RealTrigonometryUP RealTrigonometrySealed RealTrigonometryBasic ScalarNormalizationRegularity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Section Regularity.
Variable R : realType.
Local Notation S := (@RealTrigonometry.sine R).
Local Notation C := (@RealTrigonometry.cosine R).
Local Notation hN := (@scalar_absolute_value_norm R).
Local Notation N := (fun t:R^o=>`|t|).

(** Source for [reciprocal_sine_class_one]: the cosine is the actual
    continuous derivative of the scalar sine used in 3.2.7, p. 246. *)
Lemma reciprocal_sine_class_one : norm_class hN hN (fun _=>True) S 1%N.
Proof.
apply: (@norm_class_firstP R R^o R^o N N hN hN (fun _=>True) S).2.
pose D a := @scalar_coefficient_linear_map R R^o (C a).
have hD a : has_norm_differential N N (fun _=>True) S a (D a) := @real_sine_full_differential R a.
have hC a : has_norm_differential N N (fun _=>True) C a
    (@scalar_coefficient_linear_map R R^o (-S a)).
  apply: (@norm_differential_real_source R R^o N hN (fun _=>True) C a _).2; split.
  - exists 1; split; first exact: ltr01; by move=> h _.
  - change (has_normed_curve_derivative N C a (1*(-S a))).
    rewrite mul1r scalar_normed_curve_derivative; exact: real_cosine_derivative (@RealTrigonometry.laws R) a.
exists D; constructor.
- exact: (@norm_everywhere_differentiable_class_zero R R^o R^o N N hN (fun _=>True) S D (fun a _=>hD a)).
- by move=> a _; exact: hD.
- move=> a _ eps he; have [d [hd hCnear]] := norm_differential_continuous_at hN (hC a) he.
  exists d; split; first exact hd.
  move=> h _ hh v.
  have hBound : `|C (a+h) - C a| < eps := hCnear h Logic.I hh.
  change (is_true (`|v * C (a+h) - v * C a| <= eps * `|v|)).
  rewrite -mulrBr normrM [eps * _]mulrC.
  exact (ler_wpM2l (normr_ge0 v) (ltW hBound)).
Qed.

(** Source for [reciprocal_sine_graph_scalar_class]: the punctured
    graph function x ↦ sin(1/x) is of class one for the original
    norm calculus of 3.1.11, pp. 220–221. *)
Theorem reciprocal_sine_graph_scalar_class : norm_class hN hN (fun t:R^o=>t!=0)
  (fun t=>S (t^-1)) 1%N.
Proof.
apply: (@norm_class_compose_on R R^o R^o R^o N N N hN hN hN
  (fun t:R^o=>t!=0) (fun _=>True) (fun t:R^o=>t^-1) S 1%N).
- by move=> t _.
- exact: scalar_reciprocal_norm_class.
- exact: reciprocal_sine_class_one.
Qed.
End Regularity.
