(** Kolasiński, Lemma 9.3. The approximate differential on a
    measurable sheet agrees with the differential of its extension
    at common points of their domains. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness ApproximateDifferentialUP ApproximateDifferentialRemainder ApproximateDifferentialUniqueness
  NormDifferentialUP OrdinaryDifferentialOnDensityDomain.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section ComparisonSheetDifferentialAgreement.
Variables (R : realType) (k l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Variable A : set (X k.+1).
Variables f u : E k.+1 -> E l.
Variable a : E k.+1.

Theorem mk2_9_3_sheet_extension_differential_agrees (F D : Hom (E k.+1) (E l)) :
  (forall x, A x -> f x = u x) -> has_approximate_differential (N l) A f a F ->
  has_norm_differential (N k.+1) (N l) setT u a D -> F = D.
Proof.
move=> agrees approximate ordinary.
have norm_l := inner_norm_real_norm (IP l).
have density := @approximate_differential_missing_domain R k.+1 (E l) (N l) A f a F approximate.
have extension := @ordinary_differential_on_density_domain R k (E l) (N l) norm_l A f u a D
  agrees approximate.1 density ordinary.
exact: (approximate_differential_unique norm_l approximate extension).
Qed.

End ComparisonSheetDifferentialAgreement.
