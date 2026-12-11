(** Federer (1969), 4.1.33, p. 394: the signed
    boundary/divergence identity for the original variation
    measures and their actual partial orientations. Local
    normality suffices; compact support and finite total
    mass are not assumed.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureIntegralBounds
  Hom RealNormUP NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion NormalCurrentsUP NormalisedCurrentSealed
  CurrentDegreeTransport CurrentComplementaryVectorTests CurrentVectorTestDivergence
  CurrentTestDualityDivergence CurrentHodgeComplementaryIntegral
  MeasureIntegralUP SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section CurrentHodgeBoundaryDivergence.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n p:nat.
Hypothesis hp:(p.+1<=n)%N.
Local Notation X:=(R_n R n).
Local Notation q:=(n-p.+1)%N.
Local Notation hp0:=(leq_trans (leqnSn p) hp).
Local Notation hq:=(leq_subr p.+1 n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation lower:=(@current_vector_test_duality_lower R h2 n U hU p.+1 hp).
Local Notation lower0:=(@current_vector_test_duality_lower R h2 n U hU p hp0).
Local Notation div:=(@current_vector_test_divergence R h2 n p U hU).
Local Notation cast:=(@current_test_degree_transport R h2 n U hU (n-p) q.+1
  (esym (subnSK hp))).

(** Source for [current_boundary_duality_action]: both
    supporting current equalities in Federer 4.1.33,
    p. 394: boundary is transpose to d, and the
    duality/divergence sign is (-1)^(m-1), here m=q+1. *)
Theorem current_boundary_duality_action
    (S:@current_space R h2 n U hU q.+1)
    (xi:@current_vector_test_space R h2 n U hU p.+1):
  @current_value R h2 n U hU q (@current_boundary R h2 n q U hU S) (lower xi)=
    (-1:R)^+q * @current_value R h2 n U hU q.+1 S (cast (lower0 (div xi))).
Proof.
rewrite current_boundary_evaluation (@current_test_duality_divergence R h2 n p hp U hU xi).
exact: linearZ.
Qed.

Variable S:@current_space R h2 n U hU q.+1.
Hypothesis hNormal:@is_locally_normal_current R h2 n U hU q.+1 S.
Local Notation boundary:=(@current_boundary R h2 n q U hU S).

(** Source for [current_hodge_boundary_degree]: the original
    positive current and complementary vector degrees in
    Federer 4.1.33, p. 394. *)
Local Lemma current_hodge_boundary_degree:(q.+1<=n)%N.
Proof. rewrite (subnSK hp);exact:leq_subr. Qed.
(** Source for [current_hodge_boundary_complement]: the original complementary
    degrees in the signed boundary formula, Federer 4.1.33, p. 394. *)
Local Lemma current_hodge_boundary_complement:(n-q.+1=p)%N.
Proof. rewrite (subnSK hp);exact:subKn hp0. Qed.

(** Source for [current_hodge_boundary_divergence]: the full
    signed integral identity in Federer 4.1.33, p. 394.
    Each measure is the original variation of its current,
    with every representation witness and the exact original
    partial orientation. The current degree is m=q+1;
    both displayed integrands are summable compact-test pairings. *)
Theorem current_hodge_boundary_divergence
    (xi:@current_vector_test_space R h2 n U hU p.+1):
  @is_integration_representable_current R h2 n q.+1 U hU S /\
  @is_integration_representable_current R h2 n q U hU boundary /\
  forall hS:@is_integration_representable_current R h2 n q.+1 U hU S,
    forall hB:@is_integration_representable_current R h2 n q U hU boundary,
      let IB:=@current_hodge_complementary_test_pairing R h2 n q p.+1
        hq (subKn hp) U hU boundary hB xi in
      let IS:=@current_hodge_complementary_test_pairing R h2 n q.+1 p
        current_hodge_boundary_degree current_hodge_boundary_complement U hU S hS (div xi) in
      is_measure_integral (@NormalisedCurrent.measure R h2 n q U hU boundary hB) IB
        (@current_value R h2 n U hU q boundary (lower xi))%:E /\
      is_measure_integral (@NormalisedCurrent.measure R h2 n q.+1 U hU S hS) IS
        (@current_value R h2 n U hU q.+1 S (cast (lower0 (div xi))))%:E /\
      measure_lower_integral (@NormalisedCurrent.measure R h2 n q U hU boundary hB) IB=
        (((-1:R)^+q)%R%:E *
          measure_lower_integral (@NormalisedCurrent.measure R h2 n q.+1 U hU S hS) IS)%E.
Proof.
split;first exact:hNormal.1.
split;first exact:hNormal.2.
move=>hS hB IB IS.
have hIB:=@current_hodge_complementary_integral_action R h2 n q p.+1
  hq hp (erefl q) (subKn hp) U hU boundary hB xi.
have hIS:=@current_hodge_complementary_integral_action R h2 n q.+1 p
  current_hodge_boundary_degree hp0 (esym (subnSK hp))
  current_hodge_boundary_complement U hU S hS (div xi).
split;first exact:hIB.
split;first exact:hIS.
have hBoundaryValue : measure_lower_integral
    (@NormalisedCurrent.measure R h2 n q U hU boundary hB) IB =
    (@current_value R h2 n U hU q boundary (lower xi))%:E :=
  @current_hodge_complementary_integral_value R h2 n q p.+1
    hq hp (erefl q) (subKn hp) U hU boundary hB xi.
have hSourceValue : measure_lower_integral
    (@NormalisedCurrent.measure R h2 n q.+1 U hU S hS) IS =
    (@current_value R h2 n U hU q.+1 S (cast (lower0 (div xi))))%:E :=
  @current_hodge_complementary_integral_value R h2 n q.+1 p
    current_hodge_boundary_degree hp0 (esym (subnSK hp))
    current_hodge_boundary_complement U hU S hS (div xi).
rewrite hBoundaryValue hSourceValue -EFinM.
exact: (congr1 (@EFin R) (@current_boundary_duality_action S xi)).
Qed.
End CurrentHodgeBoundaryDivergence.
