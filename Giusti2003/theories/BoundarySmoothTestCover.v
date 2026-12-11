(** Giusti (2003), Theorem 10.3, p. 353, and Federer (1969),
    4.1.1, p. 345. A compact test is a finite sum of tests
    supported in the members of the open patch cover. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerNorm HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP NormRegularity NormRegularityOperations Distributions
  SmoothTestEvaluation SmoothCompactPartitionUP SmoothPartitionCompactSelection
  SmoothTestFiniteDecomposition SmoothTestScalarMultiplier SmoothFunctionSupport
  FiniteNormSmoothPartitionExistence.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundarySmoothTestCover.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation XT := (real_norm_metric_space GX).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation supp := (@smooth_function_support R X R^o NX GX U DT tv).
Variable Phi : set (set XT).
Hypothesis hPhi : forall A, Phi A -> open A.
Hypothesis hCover : (\bigcup_(A in Phi) A) = U.

Theorem giusti_10_3_smooth_test_open_cover (theta : DT) :
  exists (J : choiceType) (F : {fset J}) (psi : F -> DT),
    \sum_(s : F) psi s = theta /\
    forall s : F, exists A, Phi A /\ supp (psi s) `<=` A.
Proof.
have [J [I [w [_ [hW hRef]]]]] :=
  @finite_norm_smooth_partition_exists R X NX GX m (@coordinate_basis R m) (@coordinate_basisP R m) Phi hPhi.
rewrite hCover in hW.
have [K hK] := @smooth_test_support_bound R X R^o NX NS GX GS U E ev hE theta.
have [F [hFI hInactive]] := @smooth_partition_compact_active_selection R X NX GX U J I w hW K.
have hClass (s : F) : norm_class_all_orders GX GS U (w (val s)).
  move=> j.
  exact: (@norm_class_open_restriction R X R^o NX NS GX GS setT U (w (val s)) j
    (fun _ _=>Logic.I) hU (@smooth_partition_global_class R X NX GX U J I w hW (val s)
      (hFI (val s) (valP s)) j)).
pose M s := @smooth_test_scalar_multiplier R X R^o NX NS GX GS U E ev hE (w (val s)) (hClass s).
have hM s := @smooth_test_scalar_multiplier_laws R X R^o NX NS GX GS U E ev hE (w (val s)) (hClass s).
exists J,F,(fun s => M s theta); split.
- exact: (@smooth_test_finite_partition_identity R X R^o NX NS GX GS U E ev hE
    J I w hW K F hFI hInactive M hM theta hK).
move=> s.
have [A [hA hSupp]] := hRef (val s) (hFI (val s) (valP s)).
exists A; split=> //.
exact: subset_trans (@smooth_test_scalar_multiplier_support R X R^o NX NS GX GS U E ev hE
  (w (val s)) (hClass s) theta) hSupp.
Qed.
End BoundarySmoothTestCover.
