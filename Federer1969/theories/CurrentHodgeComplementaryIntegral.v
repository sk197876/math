(** Federer (1969), 4.1.33, p. 394: the original
    Hodge integral uses the actual partial ball-limit
    orientation of 4.1.7. Its domain is preserved exactly;
    no arbitrary normalized density replaces it. Explicit complementary
    degree equalities also cover the signed boundary calculation.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import FiniteCoordinates ExteriorDeterminant ExteriorHomogeneousProducts InnerNorm MeasureIntegralBounds NormDifferentialUP
  Hom GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorIndices FiniteExteriorPowers AlternatingForms AlternatingPairing
  InnerExterior HodgeMaps CurrentDomain CurrentSpaces CurrentCoefficientNorms
  CurrentVectorSpaces CurrentDegreeTransport CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentOrientationSealed CurrentOrientationAlmost MultivectorDualSealed
  CurrentHodgeDualityPairing CurrentComplementaryVectorTests
  PartialFunctionUP PartialFunctionBasic PartialFunctionPair
  PartialFunctionPostcomposition PartialFunctionExtensionality
  DistributionVariationDomain SmoothTestSpaces SmoothTestEvaluation
  MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentHodgeComplementaryIntegral.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m p:nat.
Hypothesis hm:(m<=n)%N.
Hypothesis hp:(p<=n)%N.
Hypothesis hMP:(n-p=m)%N.
Hypothesis hPM:(n-m=p)%N.
Local Notation X:=(R_n R n).
Local Notation hB:=(@euclidean_inner_productP R n).
Local Notation top:=(e_lambda (@coordinate_basis R n) (val (Lambda_top n))).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior (inner_norm hB) U x.
Variable T:@current_space R h2 n U hU m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation UT:=(current_domain R n U).
Local Notation P:=(@CurrentOrientation.value R h2 n m U hU T hT).
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation etaValue:=(@current_vector_test_value R h2 n U hU p).
Local Notation dual:=(hom_comp (@current_test_degree_transport R h2 n U hU (n-p) m hMP)
  (@current_vector_test_duality_lower R h2 n U hU p hp)).
Local Notation DT:=(@current_vector_test_space R h2 n U hU p).

(** Source for [current_hodge_complementary_test_pairing]: the
    literal eta dot star(T orientation) in Federer 4.1.33,
    p. 394. The partial function is defined exactly where
    the original orientation is defined. *)
Definition current_hodge_complementary_test_pairing (eta:DT):partial_function UT (\bar R):=
  partial_function_postcompose
    (partial_function_pair P (partial_function_total (fun x:UT=>etaValue eta (set_val x))))
    (fun ve=>(exterior_inner_form h2 hB ve.2
      (exterior_reindex hPM (hodge_vector h2 hB top hm ve.1)))%:E).

(** Source for [current_hodge_complementary_test_domain]: exact
    original partial-orientation domain for the integrand of
    Federer 4.1.33, p. 394. No domain is shrunk. *)
Lemma current_hodge_complementary_test_domain eta:
  partial_function_domain (current_hodge_complementary_test_pairing eta)=partial_function_domain P.
Proof.
rewrite /current_hodge_complementary_test_pairing partial_function_postcompose_domain
  partial_function_pair_domain partial_function_total_domain setIT.
by [].
Qed.

(** Source for [current_hodge_complementary_test_pairing_exact]:
    the original pointwise Hodge pairing equals the
    4.1.7 orienting-field pairing with D_(n-m) eta,
    Federer 4.1.33, p. 394, on the exact partial graph. *)
Lemma current_hodge_complementary_test_pairing_exact eta:
  @current_oriented_test_pairing R h2 n m U hU T hT (dual eta)=
    current_hodge_complementary_test_pairing eta.
Proof.
have hPoint (x:UT) (v:exterior_power X m):
    @MultivectorDual.evaluation R X m v
      (@current_test_value R h2 n U hU m (dual eta) (set_val x))=
    exterior_inner_form h2 hB (etaValue eta (set_val x))
      (exterior_reindex hPM (hodge_vector h2 hB top hm v)).
  rewrite (@MultivectorDual.laws R X m) hom_compE
    current_test_degree_transport_values
    (@current_vector_test_duality_lower_values R h2 n U hU p hp eta
      (set_val x) (set_valP x)).
  exact: (@current_hodge_complementary_pairing R h2 n m p hm hp hMP hPM
    v (etaValue eta (set_val x))).
apply:partial_function_graph_extensionality=>x z;split.
- move=>[[v a] [[hv ha] hValue]].
  exists (v,etaValue eta (set_val x));split;first by split.
  change ((exterior_inner_form h2 hB (etaValue eta (set_val x))
    (exterior_reindex hPM (hodge_vector h2 hB top hm v)))%:E=z).
  rewrite -hValue -ha.
  exact:(congr1 (@EFin R) (esym (@hPoint x v))).
- move=>[[v a] [[hv ha] hValue]].
  exists (v,@current_test_value R h2 n U hU m (dual eta) (set_val x)).
  split;first by split.
  rewrite -hValue -ha.
  exact:(congr1 (@EFin R) (@hPoint x v)).
Qed.

(** Source for [current_hodge_complementary_integral_action]:
    T(D_(n-m) eta)=||T||(eta dot star(T orientation)),
    Federer 4.1.33, p. 394. The original represented
    current and compact test suffice, including empty U,
    m=0 and n=0. The actual partial integral is summable. *)
Theorem current_hodge_complementary_integral_action eta:
  is_measure_integral mu (current_hodge_complementary_test_pairing eta)
    (@current_value R h2 n U hU m T (dual eta))%:E.
Proof.
rewrite -current_hodge_complementary_test_pairing_exact.
exact: (@current_orientation_integral_action R h2 n m U hU T hT (dual eta)).
Qed.

(** Source for [current_hodge_complementary_integral_value]: the
    same original integral as an equality of actual values,
    Federer 4.1.33, p. 394. *)
Theorem current_hodge_complementary_integral_value eta:
  measure_lower_integral mu (current_hodge_complementary_test_pairing eta)=
    (@current_value R h2 n U hU m T (dual eta))%:E.
Proof.
exact:(measure_lower_integral_unique
  (measure_lower_integral_specification mu (current_hodge_complementary_test_pairing eta))
  (current_hodge_complementary_integral_action eta).2.2).
Qed.
End CurrentHodgeComplementaryIntegral.
