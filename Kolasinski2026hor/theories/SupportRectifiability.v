(** MK2, Theorems 10.8 and 1.1. The support conclusion is
    Hausdorff almost inclusion in a countable union of
    embedded submanifolds of the indicated class. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets cardinality reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness GrassmannSubspaces EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP
  NormRegularity NormDiffeomorphismUP NormDifferentialUP NormClassOneUP RegularityStatement RegularityHolderCalculus
  HausdorffMeasure MeasureAlmostUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SupportRectifiability.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation HC := (is_holder_jet_class P).

(** A class-(k,alpha) chart and its inverse are locally
    Hölder of exponent alpha in their k-th differentials. *)
Definition mk2_is_holder_submanifold (A : set E) (k : nat) (alpha : R) :=
  forall a, A a -> exists (T C : set E) (f g : E -> E) (Z : G E m),
    is_submanifold_straightening k A a T C f g Z /\
    HC T f k alpha /\ HC C g k alpha.

Definition mk2_has_countable_manifold_cover (class : set E -> Prop) (A : set E) :=
  exists C : set (set E), countable C /\ (forall B, C B -> class B) /\
    measure_almost_included (@hausdorff_measure R X m) A (\bigcup_(B in C) B).

Lemma mk2_smooth_submanifold_is_holder (A : set E) (k : nat) (alpha : R) :
  0 < alpha -> alpha <= 1 -> @is_euclidean_smooth_submanifold R n m A ->
  mk2_is_holder_submanifold A k alpha.
Proof.
move=> alpha0 alpha1 smooth a Aa.
have [T [C [f [g [Z charts]]]]] := smooth a Aa.
have chart := submanifold_straightening_diffeomorphism (charts k.+1).
have forward := norm_diffeomorphism_forward_class chart.
have inverse := norm_diffeomorphism_inverse_class chart.
have T_interior x : T x -> norm_domain_interior N T x.
  move=> Tx; exact: ((@norm_class_continuous R E E N N hN hN T f k.+1 forward) x Tx).1.
have C_interior x : C x -> norm_domain_interior N C x.
  move=> Cx; exact: ((@norm_class_continuous R E E N N hN hN C g k.+1 inverse) x Cx).1.
exists T, C, f, g, Z; split; first exact: charts.
split.
- exact: (@regularity_holder_class_of_class R n E _ P T f k alpha T_interior alpha0 alpha1 forward).
- exact: (@regularity_holder_class_of_class R n E _ P C g k alpha C_interior alpha0 alpha1 inverse).
Qed.

Lemma mk2_smooth_cover_is_holder (A : set E) k alpha :
  0 < alpha -> alpha <= 1 ->
  mk2_has_countable_manifold_cover (@is_euclidean_smooth_submanifold R n m) A ->
  mk2_has_countable_manifold_cover (fun B => mk2_is_holder_submanifold B k alpha) A.
Proof.
move=> alpha0 alpha1 [C [countable_C [smooth_C almost_A]]].
exists C; split; first exact: countable_C.
split; last exact: almost_A.
move=> B CB; exact: mk2_smooth_submanifold_is_holder alpha0 alpha1 (smooth_C B CB).
Qed.

End SupportRectifiability.
