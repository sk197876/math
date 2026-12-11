(** Actual-space regressions for Federer (1969), 4.1.33,
    p. 394: the represented zero current on an arbitrary
    open source and the nonzero R^0 point current use
    their actual partial orientations. The oriented segment and
    a planar locally normal two-current test the positive and
    negative boundary signs on p. 394. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  CurrentSpaces CurrentEvaluation CurrentMassSealed CurrentMassFiniteAlgebra
  CurrentFiniteMassRepresentation CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentDirac CurrentDiracRadonRepresentation DiracCurrentBounds
  NormalCurrentsUP CurrentBoundary CurrentDegreeTransport CurrentSegmentMapUP
  OrientedSegmentCurrentSealed OrientedSegmentCurrentBoundary
  CurrentVectorSpaces CurrentComplementaryVectorTests CurrentHodgeIntegrals
  MeasureIntegralUP MeasureIntegralBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section HodgeZeroCurrentEndpoint.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Hypothesis hm:(m<=n)%N.
Local Notation X:=(R_n R n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation C:=(@current_space R h2 n U hU m).
(** Source for [hZero]: the actual zero current has the integration
    representation required in Federer 4.1.33, p. 394, by the finite-mass
    criterion of 4.1.7, p. 358. This is a supporting endpoint fact. *)
Local Lemma hZero:@is_integration_representable_current R h2 n m U hU (0:C).
Proof.
apply:(@current_finite_mass_representation R h2 n m U hU (0:C)).
by rewrite current_mass_zero ltry.
Qed.

(** Source for [hodge_zero_current_integral]: the original
    Hodge integrand of the actual zero current integrates
    to zero, including empty U and complementary degree
    zero, checking Federer 4.1.33, p. 394. *)
Example hodge_zero_current_integral
    (eta:@current_vector_test_space R h2 n U hU (n-m)):
  is_measure_integral (@NormalisedCurrent.measure R h2 n m U hU (0:C) hZero)
    (@current_hodge_oriented_test_pairing R h2 n m hm U hU (0:C) hZero eta) 0.
Proof.
have h:=@current_hodge_orientation_integral_action R h2 n m hm U hU (0:C) hZero eta.
rewrite (linear0 (@current_value R h2 n U hU m)) hom_zeroE in h.
exact:h.
Qed.
End HodgeZeroCurrentEndpoint.

Section HodgePointCurrentEndpoint.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Local Notation X:=(R_n R 0%N).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X
  (inner_norm (@euclidean_inner_productP R 0%N)) x).
Local Notation P:=(@dirac_current R h2 0%N Full hFull (0:X)).
Local Notation hP:=(@current_dirac_representable R h2 0%N Full hFull (0:X) I).

(** Source for [hodge_zero_dimensional_point]: the first
    original identity applies to the actual nonzero R^0
    Dirac current and its original partial orientation,
    checking the two zero degrees in 4.1.33, p. 394. *)
Example hodge_zero_dimensional_point:
  P<>0 /\forall eta:@current_vector_test_space R h2 0%N Full hFull 0%N,
    is_measure_integral (@NormalisedCurrent.measure R h2 0%N 0%N Full hFull P hP)
      (@current_hodge_oriented_test_pairing R h2 0%N 0%N (leqnn 0%N)
        Full hFull P hP eta)
      (@current_value R h2 0%N Full hFull 0%N P
        (@current_test_complementary_duality R h2 0%N Full hFull 0%N
          (leqnn 0%N) eta))%:E.
Proof.
split.
- move=>hZero.
  have [phi hOne]:=@dirac_current_unit_test R h2 0%N Full hFull (0:X) I.
  rewrite hZero (linear0 (@current_value R h2 0%N Full hFull 0%N)) hom_zeroE in hOne.
  have hBad:(1:R)=0:=esym hOne.
  by have:=@oner_neq0 R;rewrite hBad eqxx.
- move=>eta;exact:(@current_hodge_orientation_integral_action R h2 0%N 0%N
    (leqnn 0%N) Full hFull P hP eta).
Qed.
End HodgePointCurrentEndpoint.

Section HodgeSegmentBoundaryEndpoint.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X := (R_n R 1%N).
Local Notation U := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) =>
  norm_full_domain_interior (inner_norm (@euclidean_inner_productP R 1%N)) x).
Local Notation hp := (leqnn 1%N).
Local Notation D1 := (@current_vector_test_duality_lower R h2 1%N U hU 1%N hp).
Local Notation D0 := (@current_vector_test_duality_lower R h2 1%N U hU 0%N
  (leq_trans (leqnSn 0%N) hp)).
Local Notation cast := (@current_test_degree_transport R h2 1%N U hU 1%N 1%N
  (esym (subnSK hp))).
Local Notation div := (@current_vector_test_divergence R h2 1%N 0%N U hU).
Local Notation delta := (@dirac_current R h2 1%N U hU).

(** Source for [hodge_segment_boundary_positive_sign]: the last display
    of 4.1.33, p. 394, has positive sign for the oriented segment.
    Its boundary is the terminal Dirac current minus the initial one,
    by 4.1.8, p. 362. The two endpoints may be chosen independently. *)
Example hodge_segment_boundary_positive_sign (a b : X)
    (xi : @current_vector_test_space R h2 1%N U hU 1%N) :
  let hSegment : @is_current_segment_domain R 1%N U a b := fun _ _ => Logic.I in
  let S := @OrientedSegmentCurrent.value R h2 1%N U hU a b hSegment in
  @current_value R h2 1%N U hU 0%N (delta b-delta a) (D1 xi) =
    @current_value R h2 1%N U hU 1%N S (cast (D0 (div xi))).
Proof.
move=> hSegment S.
have h := @current_boundary_duality_action R h2 1%N 0%N hp U hU S xi.
have hb : @current_boundary R h2 1%N 0%N U hU S=delta b-delta a :=
  @oriented_segment_current_boundary R h2 1%N U hU a b hSegment.
by rewrite hb expr0 mul1r in h.
Qed.
End HodgeSegmentBoundaryEndpoint.

Section HodgePlanarBoundaryEndpoint.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X := (R_n R 2%N).
Variable U : set X.
Hypothesis hU : forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R 2%N)) U x.
Variable S : @current_space R h2 2%N U hU 2%N.
Hypothesis hNormal : @is_locally_normal_current R h2 2%N U hU 2%N S.
Local Notation B := (@current_boundary R h2 2%N 1%N U hU S).
Local Notation muB := (@NormalisedCurrent.measure R h2 2%N 1%N U hU B hNormal.2).
Local Notation muS := (@NormalisedCurrent.measure R h2 2%N 2%N U hU S hNormal.1).
Local Notation hp := (leqnSn 1%N).
Local Notation div := (@current_vector_test_divergence R h2 2%N 0%N U hU).
Local Notation IB := (@current_hodge_complementary_test_pairing R h2 2%N 1%N 1%N
  (leq_subr 1%N 2%N) (subKn hp) U hU B hNormal.2).
Local Notation IS := (@current_hodge_complementary_test_pairing R h2 2%N 2%N 0%N
  (leqnn 2%N) (erefl 0%N) U hU S hNormal.1).

(** Source for [hodge_planar_boundary_negative_sign]: for a planar
    locally normal two-current, the boundary variation integral in
    4.1.33, p. 394, is the negative of the source variation integral.
    Both pairings use the original partial orientations. *)
Example hodge_planar_boundary_negative_sign
    (xi : @current_vector_test_space R h2 2%N U hU 1%N) :
  measure_lower_integral muB (IB xi)=(-measure_lower_integral muS (IS (div xi)))%E.
Proof.
have h := @current_hodge_boundary_divergence R h2 2%N 0%N hp U hU S hNormal xi.
have hSign := (h.2.2 hNormal.1 hNormal.2).2.2.
have hCanonical (d : (2<=2)%N) (e : (2-2=0)%N) :
    @current_hodge_complementary_test_pairing R h2 2%N 2%N 0%N d e
      U hU S hNormal.1 (div xi)=IS (div xi).
  by rewrite (Prop_irrelevance d (leqnn 2%N)) (Prop_irrelevance e (erefl 0%N)).
rewrite (hCanonical _ _) in hSign.
change (measure_lower_integral muB (IB xi)=
  (((-1:R)^+1)%R%:E * measure_lower_integral muS (IS (div xi)))%E) in hSign.
by rewrite expr1 mulN1e in hSign.
Qed.
End HodgePlanarBoundaryEndpoint.
