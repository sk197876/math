(** Federer (1969), 4.1.33, p. 394: the original
    compact vector tests and their complementary dual forms.
    These operations abbreviate the already opaque actual
    test-space and bounded-target operators of 4.1.1 and
    4.1.7. No new smooth field or chosen test witness is
    exposed.  *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading AlternatingForms
  ExteriorHomogeneousProducts CurrentCoefficientNorms CurrentSpaces CurrentVectorSpaces
  CurrentDegreeTransport CurrentDualityCoefficients CurrentSmoothDuality
  SmoothFunctionSpaceUP SmoothTestSpaces SmoothTestEvaluation TestTargetOperator.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section CurrentComplementaryVectorTests.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation V p:=(@current_vector_smooth_space R h2 n U hU p).
Local Notation vv p:=(@current_vector_smooth_value R h2 n U hU p).
Local Notation hV p:=(@current_vector_smooth_space_laws R h2 n U hU p).
Local Notation E p:=(@current_smooth_space R h2 n U hU p).
Local Notation ev p:=(@current_smooth_value R h2 n U hU p).
Local Notation hE p:=(@current_smooth_space_laws R h2 n U hU p).

(** Source for [current_vector_test_space]: the actual
    D(U,Lambda_p R^n) in Federer 4.1.33, p. 394. *)
Definition current_vector_test_space p:lmodType R:=smooth_test_space (hV p).

(** Source for [current_vector_test_value]: actual pointwise
    values of the original compact vector test, 4.1.33,
    p. 394, using the 4.1.1 evaluation map. *)
Definition current_vector_test_value p:current_vector_test_space p->X->exterior_power X p:=
  smooth_test_value (hV p).

(** Source for [current_vector_test_duality_lower]: the
    original D_p on compact multivector tests, supporting
    Federer 4.1.33, p. 394. This is an abbreviation
    of the already sealed target operator, applied to
    the public bounded complementary duality. *)
Definition current_vector_test_duality_lower p (hp:(p<=n)%N):
    Hom (current_vector_test_space p) (@current_test_space R h2 n U hU (n-p)):=
  @test_target_operator R X (exterior_power X p) (A_m X R^o (n-p)) NX
    (@current_vector_mass R h2 n p) (@current_form_comass R h2 n (n-p))
    hNX (@current_vector_mass_real_norm R h2 n p) (@current_form_comass_real_norm R h2 n (n-p))
    U (V p) (E (n-p)) (vv p) (ev (n-p)) (hV p) (hE (n-p))
    (@current_duality_lower_coefficient R h2 n p hp)
    (@current_duality_lower_bounded R h2 n p hp).

(** Source for [current_vector_test_duality_lower_values]:
    D_p acts pointwise on every original compact vector
    test, supporting Federer 4.1.33, p. 394. *)
Lemma current_vector_test_duality_lower_values p (hp:(p<=n)%N) eta x:
  U x->@current_test_value R h2 n U hU (n-p)
    (current_vector_test_duality_lower hp eta) x=
    @current_duality_lower_coefficient R h2 n p hp
      (current_vector_test_value eta x).
Proof. exact:test_target_operator_value. Qed.

(** Source for [current_vector_test_duality_lower_inclusion]:
    the actual test and smooth D_p have identical
    representatives, supporting the boundary calculation in
    Federer 4.1.33, p. 394. *)
Lemma current_vector_test_duality_lower_inclusion p (hp:(p<=n)%N) eta:
  smooth_test_inclusion (hE (n-p)) (current_vector_test_duality_lower hp eta)=
    @current_smooth_duality_lower R h2 n p hp U hU
      (smooth_test_inclusion (hV p) eta).
Proof. exact:test_target_operator_inclusion. Qed.

(** Source for [current_test_complementary_duality]: the
    original D_(n-m) eta as an actual m-form test,
    Federer 4.1.33, p. 394. Only the natural-number
    identity n-(n-m)=m is transported. *)
Definition current_test_complementary_duality m (hm:(m<=n)%N):
    Hom (current_vector_test_space (n-m)) (@current_test_space R h2 n U hU m):=
  hom_comp (@current_test_degree_transport R h2 n U hU (n-(n-m)) m (subKn hm))
    (current_vector_test_duality_lower (leq_subr m n)).

(** Source for [current_test_complementary_duality_values]:
    the original complementary pointwise duality values,
    supporting Federer 4.1.33, p. 394. *)
Lemma current_test_complementary_duality_values m (hm:(m<=n)%N) eta x:
  U x->@current_test_value R h2 n U hU m
    (current_test_complementary_duality hm eta) x=
    form_reindex (subKn hm)
      (@current_duality_lower_coefficient R h2 n (n-m) (leq_subr m n)
        (current_vector_test_value eta x)).
Proof.
move=>hx;rewrite /current_test_complementary_duality hom_compE
  current_test_degree_transport_values current_vector_test_duality_lower_values //.
Qed.
End CurrentComplementaryVectorTests.
