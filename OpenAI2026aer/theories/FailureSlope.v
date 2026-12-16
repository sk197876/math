(** OpenAI (2026), Lemma 7.2. A bound for the variation of the slope *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormClassHigherFields NormRegularityOperations NormRegularityLocal
  NormHigherDifferentialLocal NormHigherDifferentialArithmetic NormHigherDifferentialConstant
  NormHigherDifferentialFiniteSums.

From Federer Require Import NormOperatorNormUP.
From OpenAI2026aer Require Import OperatorCalculus GluedJet.
From Federer Require Import NormDifferentialArithmetic NormDifferentialSubtraction.
From OpenAI2026aer Require Import GluedJetEvaluation GluedProduct GluedJetPair
  FailureScale.
From Federer Require Import NormHigherDifferentialPostcompose ContinuousMultilinearPostcompose
  NormRegularityLinearMaps.
From OpenAI2026aer Require Import InwardAffine InwardHigher.
From Federer Require Import LinearBasis NormDifferentialConvexBound InnerConvex
  NormOpenDomainLaws NormClassZeroComposition.
From OpenAI2026aer Require Import GluedOperator.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSlope.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).

(** Source for [aer_failure_slope]: blueprint ce:failed,
    eq:st:gauge-bound. Write the slope in the coordinates
    based at the centre of the fitting disk. *)
Definition aer_failure_slope (A : set X) (L : X -> Y) (D : X -> Hom X Y) (r : R) :=
  [ /\ norm_class gx gy A L 2%N,
    (forall x, A x -> has_norm_differential NX NY A L x (D x)),
    (forall x, A x -> NY (L x) < r) &
    forall x, A x -> [ /\ NY (L x-L 0) <= NX x,
      (forall v, NY (D x v) <= NX v) &
      forall v, NY (D x v-D 0 v) <= NX x* NX v ] ].

(** Source for [aer_failure_frame_bound]: blueprint ce:failed,
    eq:st:gauge-bound. These are the bounds required before
    changing the normal frame by a rotation. *)
Definition aer_failure_frame_bound (A : set X) (F : X -> Y) (D : X -> Hom X Y) (k : R) :=
  [ /\ norm_class gx gy A F 2%N,
    (forall x, A x -> has_norm_differential NX NY A F x (D x)),
    (forall x, A x -> forall u, NY (D x u) <= k* NX u) &
    forall x, A x -> NY (F x-F 0) <= k* NX x /\
      forall u, NY (D x u-D 0 u) <= k* NX x* NX u ].
End FailureSlope.
