(** Federer (1969), 4.1.31, p. 390:
    equality of the actual local currents
    preserves the original maximal partial
    orientation, including its precise domain.
    The original representability witnesses carry
    propositions only. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  CurrentOrientationSealed PartialFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_orientation_equal_currents]:
    identify the original ball-limit fields
    after the exact local current
    equality in 4.1.31, p. 390.
    Neither field is replaced by an
    independently chosen conull representative. *)
Theorem current_orientation_equal_currents
    (R : realType) (h2 : (1 + 1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T S : @current_space R h2 n U hU m)
    (hT : @is_integration_representable_current R h2 n m U hU T)
    (hS : @is_integration_representable_current R h2 n m U hU S)
    (b : current_domain R n U) (v : exterior_power (R_n R n) m) :
  T = S ->
  (partial_function_graph (@CurrentOrientation.value R h2 n m U hU T hT) b v <->
   partial_function_graph (@CurrentOrientation.value R h2 n m U hU S hS) b v).
Proof.
move=> hEqual; subst S.
have -> : hS = hT := Prop_irrelevance _ _.
by [].
Qed.
