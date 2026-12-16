(** Kolasiński, Lemma 9.18. A unit test for the negative norm
    has operator gradient norm at most one. At slopes in the small
    ball of 7.4 the modified Euler action uses the area differential. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm EuclideanHomInnerCharts
  HilbertFormCompactness EuclideanHomOperator EuclideanHomCompositionBound Distributions SmoothTestEvaluation CurrentMapDifferential
  RealNormUP NormDifferentialUP ContinuousMultilinearSealed ContinuousMultilinearOne
  NormHigherDifferentialUP NormHigherDifferentialFirst NormDifferentialDirectional.
From MK2 Require Import NegativeNorms AreaIntegrand.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetUnitTest.
Variables (R : realType) (k l : nat).
Local Notation X := (R_n R k).
Local Notation Y := (R_n R l).
Local Notation NX := (inner_norm (@euclidean_inner_productP R k)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R l)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R k)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R l)).
Variable U : set X.
Hypothesis open_U : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X Y NX NY hNX hNY U open_U).
Local Notation tv := (@distribution_test_value R X Y NX NY hNX hNY U open_U).

Theorem mk2_9_18_unit_test_operator_gradient (theta : DT) :
  (@mk2_6_6_test_norm R k l U open_U 0 +oo theta <= 1)%E ->
  forall x, U x -> euclidean_operator_norm (@current_map_differential R k l U (tv theta) x) <= 1.
Proof.
move=> unit x in_U.
exact: (le_trans (euclidean_operator_le_hilbert_norm _)
  (@mk2_6_6_unit_test_gradient R k l U open_U theta unit x in_U)).
Qed.

End DecaySheetUnitTest.

Section DecaySheetAreaDifferential.
Variables (R : realType) (k l : nat).
Local Notation H := (Hom (R_n R k) (R_n R l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation hNH := (inner_norm_real_norm (@euclidean_hom_inner_productP R k l)).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation habs := (scalar_absolute_value_norm R).
Local Notation Z j := (@ContinuousMultilinear.space R j H R^o NH abs hNH habs).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j H R^o NH abs hNH habs).
Local Notation ZN j := (@ContinuousMultilinear.norm R j H R^o NH abs hNH habs).
Local Notation hZ j := (@ContinuousMultilinear.laws R j H R^o NH abs hNH habs).
Local Notation Phi := (@mk2_7_2_area_integrand R k l).
Variables (G : H -> R) (D E : H -> Z 1%N) (eta : R).

Theorem mk2_9_18_modified_differential_is_area (A : H) (L : Hom H R^o) :
  has_norm_higher_differential NH (fun j => ev j) (fun j => ZN j) setT Phi 1%N A (D A) ->
  has_norm_higher_differential NH (fun j => ev j) (fun j => ZN j) setT G 1%N A (E A) ->
  (forall X, NH X <= eta -> D X = E X) -> NH A <= eta ->
  has_norm_differential NH abs setT G A L ->
  has_norm_differential NH abs setT Phi A L.
Proof.
move=> area modified agrees small gradient.
have first (f : H -> R) (W : Z 1%N) :=
  @norm_higher_differential_first R H R^o NH abs hNH habs (fun j => Z j)
    (fun j => ev j) (fun j => ZN j) (fun j => hZ j) setT f A W.
have dPhi := (first Phi (D A)).1 area.
have dG := (first G (E A)).1 modified.
have equal := norm_differential_unique hNH habs dG gradient.
by rewrite (agrees A small) equal in dPhi.
Qed.

End DecaySheetAreaDifferential.
