(** MK2, Remark 7.5. The norms in the approximation estimates are
    the operator norm and actual Hilbert norm of the differential. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import GrassmannAbbreviations Hom InnerNorm
  EuclideanHomInnerCharts EuclideanHomOperator EuclideanHomCompositionBound.
Import GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [mk2_7_5_differential_norm_comparison]: MK2 7.5.
    The dimension in the bound is the source dimension. *)
Lemma mk2_7_5_differential_norm_comparison (R : realType) m n
    (L : Hom (R_n R m) (R_n R n)) :
  euclidean_operator_norm L <= inner_norm (@euclidean_hom_inner_productP R m n) L /\
  inner_norm (@euclidean_hom_inner_productP R m n) L <=
    Num.sqrt m%:R * euclidean_operator_norm L.
Proof.
split.
- exact: euclidean_operator_le_hilbert_norm.
- exact: euclidean_hilbert_le_dimension_operator_norm.
Qed.
