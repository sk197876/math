(** OpenAI (2026), introduction and Theorem 1.1. The trace condition
    in the definition of regularity is the vanishing of the mean
    curvature vector in Allard (1972), 2.5(2)–(3), p. 423. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric FiniteInnerSmoothSubmanifoldUP FiniteCoordinates.
From Allard Require Import AllardFiniteSecondFundamentalForm
  AllardFiniteMeanCurvature AllardFiniteTangentProjector AllardOrthogonalProjectors.
From OpenAI2026aer Require Import RegularityStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [aer_minimality_iff]: blueprint thm:main, by
    Allard (1972), 2.5(1)–(3), p. 423. *)
Lemma aer_minimality_iff (R : realType) (n m : nat) (S : set (R_n R n)) :
  @aer_is_smooth_minimal_submanifold R n m S <->
  @is_euclidean_smooth_submanifold R n m S /\
  forall x, S x -> @allard_is_finite_mean_curvature R n m S x 0.
Proof.
split=> [ [smooth trace_zero]|[smooth mean_zero] ]; split=> // x Sx.
- have [b [e [form orthonormal tangent trace]]] := trace_zero x Sx.
  rewrite -trace.
  exact: (@allard_finite_mean_curvature_frame R n m S x b e
    (euclidean_smooth_submanifold_class smooth 2%N) Sx form orthonormal tangent).
have class2 := @euclidean_smooth_submanifold_class R n m S smooth 2%N.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S x class2 Sx.
have is_proj := @allard_finite_tangent_projector_rank R n m S 2%N x isT class2 Sx.
have [e [orthonormal tangent]] := (orthogonal_projector_frame
  (@euclidean_inner_productP R n) (@coordinate_basisP R n) m
  (@allard_finite_tangent_projector R n m S x)).1 is_proj.
exists b, e; split=> //.
exact: (@allard_finite_mean_curvature_unique R n m S x _ 0 class2 Sx
  (@allard_finite_mean_curvature_frame R n m S x b e class2 Sx form orthonormal tangent)
  (mean_zero x Sx)).
Qed.
