(** Federer (1969), 4.1.33, p. 394: the original
    Hodge integral uses the actual partial ball-limit
    orientation of 4.1.7. Its domain is preserved exactly;
    no arbitrary normalized density replaces it.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentOrientationSealed
  CurrentOrientationAlmost CurrentComplementaryVectorTests CurrentHodgeComplementaryIntegral
  PartialFunctionUP MeasureIntegralUP MeasureIntegralBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentHodgeOrientationIntegral.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Hypothesis hm:(m<=n)%N.
Local Notation X:=(R_n R n).
Local Notation hB:=(@euclidean_inner_productP R n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior (inner_norm hB) U x.
Variable T:@current_space R h2 n U hU m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation UT:=(current_domain R n U).
Local Notation P:=(@CurrentOrientation.value R h2 n m U hU T hT).
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation dual:=(@current_test_complementary_duality R h2 n U hU m hm).
Local Notation DT:=(@current_vector_test_space R h2 n U hU (n-m)).

(** Source for [current_hodge_oriented_test_pairing]: the
    literal eta dot star(T orientation) in Federer 4.1.33,
    p. 394. The partial function is defined exactly where
    the original orientation is defined. *)
Definition current_hodge_oriented_test_pairing (eta:DT):partial_function UT (\bar R):=
  @current_hodge_complementary_test_pairing R h2 n m (n-m) hm (erefl (n-m)%N)
    U hU T hT eta.

(** Source for [current_hodge_oriented_test_domain]: exact
    original partial-orientation domain for the integrand of
    Federer 4.1.33, p. 394. No domain is shrunk. *)
Lemma current_hodge_oriented_test_domain eta:
  partial_function_domain (current_hodge_oriented_test_pairing eta)=partial_function_domain P.
Proof.
exact: (@current_hodge_complementary_test_domain R h2 n m (n-m)
  hm (erefl (n-m)%N) U hU T hT eta).
Qed.

(** Source for [current_hodge_oriented_test_pairing_exact]:
    the original pointwise Hodge pairing equals the
    4.1.7 orienting-field pairing with D_(n-m) eta,
    Federer 4.1.33, p. 394, on the exact partial graph. *)
Lemma current_hodge_oriented_test_pairing_exact eta:
  @current_oriented_test_pairing R h2 n m U hU T hT (dual eta)=
    current_hodge_oriented_test_pairing eta.
Proof.
exact: (@current_hodge_complementary_test_pairing_exact R h2 n m (n-m)
  hm (leq_subr m n) (subKn hm) (erefl (n-m)%N) U hU T hT eta).
Qed.

(** Source for [current_hodge_orientation_integral_action]:
    T(D_(n-m) eta)=||T||(eta dot star(T orientation)),
    Federer 4.1.33, p. 394. The original represented
    current and compact test suffice, including empty U,
    m=0 and n=0. The actual partial integral is summable. *)
Theorem current_hodge_orientation_integral_action eta:
  is_measure_integral mu (current_hodge_oriented_test_pairing eta)
    (@current_value R h2 n U hU m T (dual eta))%:E.
Proof.
exact: (@current_hodge_complementary_integral_action R h2 n m (n-m)
  hm (leq_subr m n) (subKn hm) (erefl (n-m)%N) U hU T hT eta).
Qed.

(** Source for [current_hodge_orientation_integral_value]: the
    same original integral as an equality of actual values,
    Federer 4.1.33, p. 394. *)
Theorem current_hodge_orientation_integral_value eta:
  measure_lower_integral mu (current_hodge_oriented_test_pairing eta)=
    (@current_value R h2 n U hU m T (dual eta))%:E.
Proof.
exact: (@current_hodge_complementary_integral_value R h2 n m (n-m)
  hm (leq_subr m n) (subKn hm) (erefl (n-m)%N) U hU T hT eta).
Qed.
End CurrentHodgeOrientationIntegral.
