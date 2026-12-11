(** Federer (1969), 4.1.28(5), p. 385:
    the original variation of a current on U
    is viewed on the ambient Euclidean space
    by the original inclusion of U. Specify
    every set value before proving existence or
    choosing an opaque value. The source measure
    is the actual normalized variation of 4.1.7,
    pp. 357–358. *)
From mathcomp Require Import functions boolp all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion NormalisedCurrentSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [is_current_open_ambient_variation]:
    ||T|| in the ambient notation of Federer
    4.1.28(5), p. 385, with its exact
    original U measure from 4.1.7. Outside U
    no new mass or source point is inserted. *)
Definition is_current_open_ambient_variation (R : realType)
    (h2 : (1+1 : R) != 0) n m (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU m)
    (hT : @is_integration_representable_current R h2 n m U hU T)
    (gamma : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) -> \bar R) : Prop :=
  forall A, gamma A = @NormalisedCurrent.measure R h2 n m U hU T hT
    ((@set_val _ U) @^-1` A).

(** Source for [current_open_ambient_variation_unique]:
    the exact original set values determine one
    ambient variation, supporting 4.1.28(5), p. 385.
    This law does not inspect a construction. *)
Theorem current_open_ambient_variation_unique (R : realType)
    (h2 : (1+1 : R) != 0) n m U hU T hT gamma delta :
  @is_current_open_ambient_variation R h2 n m U hU T hT gamma ->
  @is_current_open_ambient_variation R h2 n m U hU T hT delta -> gamma = delta.
Proof.
move=> hGamma hDelta; apply: funext => A.
by rewrite (hGamma A) (hDelta A).
Qed.
