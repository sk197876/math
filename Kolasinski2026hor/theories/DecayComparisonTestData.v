(** MK2, proof of Lemma 9.13. Scalar distribution tests on
    the base are globally smooth by their zero-extension
    convention, and their compact support stays in the base. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormRegularity NormDifferentialUP NormClassOneUP
  SmoothCompactSet SmoothFunctionSupport SmoothTestEvaluation Distributions.
From Simon1983 Require Import CompactChartFieldExtension.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonTestData.
Variables (R : realType) (k : nat).
Local Notation E := (R_n R k).
Local Notation IP := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation XN := (real_norm_metric_space hN).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Variables (A : set E) (hA : forall x, A x -> norm_domain_interior N A x).
Local Notation Test := (@distribution_test_space R E R^o N abs hN hAbs A hA).
Local Notation value := (@distribution_test_value R E R^o N abs hN hAbs A hA).
Local Notation test_laws := (@distribution_smooth_laws R E R^o N abs hN hAbs A hA).

Theorem mk2_9_13_comparison_scalar_test_data (theta : Test) :
  exists (K : smooth_compact_set hN setT) (Dtheta : E -> Hom E R^o),
    [ /\ smooth_compact_carrier K `<=` A,
      (forall x, ~ smooth_compact_carrier K x -> value theta x = 0),
      norm_class_all_orders hN hAbs setT (value theta) &
      forall x, has_norm_differential N abs setT (value theta) x (Dtheta x) ].
Proof.
have [C support_C] := smooth_test_support_bound test_laws theta.
have C_A := smooth_compact_in_domain C.
have compact_C := smooth_compact_is_compact C.
have closed_C := compact_closed (@metric_hausdorff R XN) compact_C.
have smooth_local : norm_class_all_orders hN hAbs A (value theta).
  exact: (smooth_test_value_smooth test_laws theta).
have off_C x : A x -> ~ smooth_compact_carrier C x -> value theta x = 0.
  move=> Ax outside; apply: contrapT=> nonzero.
  apply: outside; apply: support_C; split; first exact: Ax.
  exact: subset_closure nonzero.
have [f [smooth_f agrees off_f]] := @simon_7_2_compact_chart_field_extension R E R^o N abs
  hN hAbs A (smooth_compact_carrier C) (value theta) closed_C C_A smooth_local off_C.
have equal : f = value theta.
  apply: funext=> x; case: (pselect (A x))=> Ax; first exact: agrees.
  have outside : ~ smooth_compact_carrier C x by move=> Cx; exact: Ax (C_A x Cx).
  exact: (eq_trans (off_f x outside) (esym (smooth_test_value_outside test_laws theta Ax))).
rewrite equal in smooth_f off_f.
have [Dtheta differential] := (norm_class_firstP hN hAbs setT (value theta)).1 (smooth_f 1%N).
pose K := @Build_smooth_compact_set R E N hN setT (smooth_compact_carrier C)
  (subsetT (smooth_compact_carrier C)) compact_C.
exists K, Dtheta; split.
- exact: C_A.
- exact: off_f.
- exact: smooth_f.
- move=> x; exact: (@norm_class_one_differential R E R^o N abs setT (value theta) Dtheta differential x Logic.I).
Qed.

End DecayComparisonTestData.
