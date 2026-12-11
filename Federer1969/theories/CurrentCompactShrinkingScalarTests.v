(** Federer (1969), 4.1.28, p. 385:
    realise the shrinking support cutoffs as actual
    original zero-form tests on the given open U.
    Their raw scalar values, neighbourhood plateaus and
    [0,1] bounds are retained together. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormRegularityOperations InnerNorm
  HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  AlternatingForms AlternatingZero CurrentSpaces SmoothCompactSet
  SmoothFunctionSpaceUP SmoothTestSpaces SmoothTestEvaluation CompactSupportFunctionUP
  SmoothCompactCutoffUP CurrentScalarCompactFunction SmoothCompactShrinkingCutoffs.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_compact_shrinking_scalar_tests_exists]:
    the test-form version of the support trimming
    cutoffs used in 4.1.28, p. 385. No
    change of the original test topology or
    extension of a nonsmooth form is involved. *)
Theorem current_compact_shrinking_scalar_tests_exists
    (R : realType) (h2 : (1+1:R)!=0) n
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U) :
  exists (chi : nat -> R_n R n -> R)
    (gamma : nat -> @current_test_space R h2 n U hU 0%N),
    (forall i, is_smooth_compact_cutoff
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      U (smooth_compact_carrier K) (chi i)) /\
    (forall i x, 0 <= chi i x <= 1) /\
    (forall x, ~smooth_compact_carrier K x ->
      exists N, forall i, (N <= i)%N -> chi i x = 0) /\
    (forall i x, U x -> @current_test_value R h2 n U hU 0%N (gamma i) x=
      @zero_form R (R_n R n) R^o (chi i x)).
Proof.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose M := real_norm_metric_space hNX.
pose hAbs := @scalar_absolute_value_norm R.
have [chi [hChi [hBounds hOff]]] := @smooth_compact_shrinking_cutoffs_exists
  R X NX hNX n (@coordinate_basis R n) (@coordinate_basisP R n) U hU K.
have hChoice i : exists gamma : @current_test_space R h2 n U hU 0%N,
    forall x, U x -> @current_test_value R h2 n U hU 0%N gamma x=
      @zero_form R X R^o (chi i x).
  pose C := @Build_smooth_compact_set R X NX hNX U
    (@real_function_support R M (chi i))
    (smooth_cutoff_support_in_domain (hChi i)) (smooth_cutoff_compact (hChi i)).
  have hSmooth : norm_class_all_orders hNX hAbs U (chi i).
    move=> k; exact: (@norm_class_open_restriction R X R^o NX
      (fun c : R^o => `|c|) hNX hAbs (fun _ => True) U (chi i) k
      (fun _ _ => Logic.I) hU (smooth_cutoff_class (hChi i) k)).
  have [gamma [hValue _]] := @current_scalar_compact_function_exists
    R h2 n U hU C (chi i) hSmooth
    (fun x hx => @real_function_zero_off_support R M (chi i) x hx).
  by exists gamma.
pose gamma i := projT1 (cid (hChoice i)).
exists chi,gamma; split; first exact: hChi.
split; first exact: hBounds.
split; first exact: hOff.
move=> i; exact: projT2 (cid (hChoice i)).
Qed.
