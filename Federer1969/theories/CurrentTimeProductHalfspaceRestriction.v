(** Federer (1969), 4.1.32, p. 393: the original
    closed-side split commutes with the spatial factor of
    [0,1] times T. Reuse the actual Cartesian product, its exact
    product variation from 4.1.8, and every mixed separated-test
    equation. No mass or compact-support hypothesis is needed.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import LatticeL1ApproximationLaws
  Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanBlockLinearMaps EuclideanCartesianMap
  ExteriorGrading AlternatingForms AlternatingPairing CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed MultivectorDualSealed
  CurrentCartesianDomain CurrentCartesianDomainMapsSealed
  CurrentCartesianDomainMapsLaws CurrentCartesianMeasureSealed
  CurrentCartesianMeasureRadon CurrentCartesianDensityMeasurable
  CurrentCartesianDensityTestPairing CurrentCartesianProductUP
  CurrentCartesianProductUnique CurrentCartesianProductSealed
  CurrentCartesianTestProductSealed CurrentDegreeTransport
  CurrentJoinDomain CurrentJoinTimeRepresentation CurrentJoinTimeProductRepresentation
  HalfspaceCurrentRestriction PolyhedralHalfspaceGeometry
  CurrentMeasurableRestriction CharacteristicFunctionUP CharacteristicFunctionSealed
  RealSubsetCharacteristicIntegral DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP PartialFunctionUP PartialFunctionBasic
  PartialFunctionPrecomposition MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasureBijectionIntegralTransport ProductMeasure
  SeparatedProductIntegral SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentTimeProductHalfspaceRestriction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation Time:=(fun _:R_n R 1%N=>True).
Local Notation hTime:=(fun (t:R_n R 1%N) (_:True)=>
  @norm_full_domain_interior R (R_n R 1%N)
    (inner_norm (@euclidean_inner_productP R 1%N)) t).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R n U).
Local Notation TT:=(current_domain R 1%N Time).
Local Notation TimeU:=(@euclidean_cartesian_set R 1%N n Time U).
Local Notation hTimeU:=(@current_cartesian_domain_open R 1%N n
  Time U hTime hU).
Local Notation CT:=(current_domain R (1+n)%N TimeU).
Local Notation PT:=(Choice.clone (TT*UT)%type _).
Local Notation D:=(@CartesianCurrentDomain.split R 1%N n Time U).
Local Notation J:=(@CartesianCurrentDomain.join R 1%N n Time U).
Local Notation I:=(@current_join_time_segment R h2).
Local Notation hI:=(@current_join_time_representable R h2).
Variable T:@current_space R h2 n U hU j.
Hypothesis hT:@is_integration_representable_current R h2 n j U hU T.
Local Notation hNI:=(@NormalisedCurrent.laws R h2 1%N 1%N
  Time hTime I hI).
Local Notation hNT:=(@NormalisedCurrent.laws R h2 n j U hU T hT).
Local Notation alpha:=(@NormalisedCurrent.measure R h2 1%N 1%N
  Time hTime I hI).
Local Notation beta:=(@NormalisedCurrent.measure R h2 n j U hU T hT).
Local Notation xi:=(@NormalisedCurrent.auxiliary_density R h2 1%N 1%N
  Time hTime I hI).
Local Notation eta:=(@NormalisedCurrent.auxiliary_density R h2 n j U hU T hT).
Local Notation hAlpha:=(distribution_representation_measure
  (normalised_distribution_representation_laws hNI)).
Local Notation hBeta:=(distribution_representation_measure
  (normalised_distribution_representation_laws hNT)).
Local Notation mu:=(product_measure hAlpha hBeta).
Local Notation hm:=(product_measure_is_measure hAlpha hBeta).
Local Notation lambda:=(@CartesianCurrentMeasure.value R 1%N n
  Time U alpha beta hAlpha hBeta).
Local Notation hLambda:=(@current_cartesian_measure_is_measure R 1%N n
  Time U alpha beta hAlpha hBeta).
Local Notation hBij:=(@current_cartesian_measure_bijection R 1%N n
  Time U alpha beta hAlpha hBeta).
Local Notation zeta:=(@current_cartesian_density R 1%N n 1%N j Time U xi eta).
Local Notation P:=(@CartesianCurrentProduct.value R h2 1%N n 1%N j
  Time U hTime hU I T).
Variable hP:@is_integration_representable_current R h2 (1+n)%N
  (1+j)%N TimeU hTimeU P.
Variable a:Hom X R^o.
Variable c:R.
Local Notation B:=[set x:UT|a (set_val x)<=c].
Local Notation chi:=(@CharacteristicFunction.value R UT B).
Local Notation hChi:=(@CharacteristicFunction.laws R UT B).
Local Notation b:=(hom_comp a (@euclidean_last_block_map R 1%N n)).
Local Notation Q:=[set z:CT|b (set_val z)<=c].
Local Notation chiQ:=(@CharacteristicFunction.value R CT Q).
Local Notation hChiQ:=(@CharacteristicFunction.laws R CT Q).
Local Notation ST:=(@halfspace_current_restriction R h2 n j U hU a c T hT).
Local Notation SP:=(@halfspace_current_restriction R h2 (1+n)%N
  (1+j)%N TimeU hTimeU b c P hP).
Local Notation Pure:=(fun k l=>@CartesianTestProduct.value R h2 1%N n
  Time U hTime hU k l).

(** Source for [time_product_halfspace_characteristic]: the closed
    spatial halfspace in the original time product is exactly the
    inverse image under its second coordinate, supporting the
    two-side cone argument in Federer 4.1.32, p. 393. *)
Local Lemma time_product_halfspace_characteristic z:
  chiQ z=chi (D z).2.
Proof.
have hMembership:Q z<->B (D z).2.
  have hLast:=((@CartesianCurrentDomain.laws R 1%N n Time U).2 z).2.
  change ((b (set_val z)<=c) <-> (a (set_val (D z).2)<=c)).
  by rewrite hom_compE hLast.
case:(pselect (Q z))=>hz.
- rewrite (characteristic_on_set hChiQ hz).
  by rewrite (characteristic_on_set hChi (hMembership.1 hz)).
- have hOutside : ~B (D z).2 := fun hx=>hz (hMembership.2 hx).
  by rewrite (characteristic_off_set hChiQ hz) (characteristic_off_set hChi hOutside).
Qed.

(** Source for [time_product_halfspace_restriction_action]: the
    exact restricted Cartesian current has the old spatial
    characteristic times the old product-density integral, as used
    in Federer 4.1.32, p. 393. Every normalization witness hP is
    permitted; the original variation is retained in the proof. *)
Local Lemma time_product_halfspace_restriction_action phi:
  is_measure_integral lambda (real_total_integrand (fun z:CT=>
    chi (D z).2*@MultivectorDual.evaluation R (R_n R (1+n)%N)
      (1+j)%N (zeta z)
      (@current_test_value R h2 (1+n)%N TimeU hTimeU (1+j)%N
        phi (set_val z))))
    (@current_value R h2 (1+n)%N TimeU hTimeU (1+j)%N SP phi)%:E.
Proof.
pose rho:=@NormalisedCurrent.measure R h2 (1+n)%N (1+j)%N
  TimeU hTimeU P hP.
pose theta:=@NormalisedCurrent.auxiliary_density R h2 (1+n)%N (1+j)%N
  TimeU hTimeU P hP.
have hAction:=@current_measurable_restriction_action R h2 (1+n)%N
  (1+j)%N TimeU hTimeU P hP Q
  (@halfspace_current_restriction_measurable R h2 (1+n)%N
    (1+j)%N TimeU hTimeU b c P hP) phi.
have hIntegral:=(@real_subset_characteristic_integral R CT rho Q chiQ
  (fun z:CT=>pairing (theta z)
    (@current_test_value R h2 (1+n)%N TimeU hTimeU (1+j)%N phi (set_val z)))
  (@current_value R h2 (1+n)%N TimeU hTimeU (1+j)%N SP phi)%:E hChiQ).1 hAction.
have hVariation:=@current_join_time_product_variation R h2 n j U hU T hT hP.
rewrite /rho hVariation in hIntegral.
have hTime:=@current_join_time_product_time_agreement R h2 n j U hU T hT.
have hDensity:=@current_join_time_product_density_agreement R h2 n j U hU T hT hP.
apply:(@measure_integral_almost_equal R CT lambda hLambda _ _ _ hIntegral).
apply:(@measure_almost_everywhere_mono R CT lambda hLambda _ _ _
  (measure_almost_everywhere_and hLambda hTime hDensity))=>z [hTimeZ hDensityZ].
have hz:theta z=zeta z.
  rewrite /current_cartesian_density hTimeZ.
  exact:hDensityZ.
exists (chi (D z).2*@MultivectorDual.evaluation R (R_n R (1+n)%N)
  (1+j)%N (zeta z)
  (@current_test_value R h2 (1+n)%N TimeU hTimeU (1+j)%N phi (set_val z)))%:E.
split;rewrite real_total_integrand_graph=>//.
by rewrite time_product_halfspace_characteristic hz MultivectorDual.laws.
Qed.

(** Source for [current_time_product_halfspace_restriction]:
    [0,1] times (T restricted A) equals ([0,1] times T)
    restricted to the corresponding spatial halfspace, the exact
    product split behind Federer 4.1.32, p. 393. No normality,
    finite mass, compact support or null-boundary premise is added. *)
Theorem current_time_product_halfspace_restriction:
  SP=@CartesianCurrentProduct.value R h2 1%N n 1%N j
    Time U hTime hU I ST.
Proof.
apply:(@current_cartesian_product_unique R h2 1%N n 1%N j
  Time U hTime hU I ST SP
  (@CartesianCurrentProduct.value R h2 1%N n 1%N j
    Time U hTime hU I ST)); last exact:(@CartesianCurrentProduct.laws R h2
      1%N n 1%N j Time U hTime hU I ST).
split.
- move=>s t.
  pose f x:=@MultivectorDual.evaluation R (R_n R 1%N) 1%N
    (xi x) (@current_test_value R h2 1%N Time hTime 1%N s (set_val x)).
  pose g x:=chi x*@MultivectorDual.evaluation R X j
    (eta x) (@current_test_value R h2 n U hU j t (set_val x)).
  have hIS:=distribution_representation_action
    (normalised_distribution_representation_laws hNI) s.
  have hIT:=@current_measurable_restriction_action R h2 n j U hU T hT
    B (@halfspace_current_restriction_measurable R h2 n j U hU a c T hT) t.
  have hITotal:=(@real_subset_characteristic_integral R UT beta B chi
    (fun x:UT=>pairing (eta x)
      (@current_test_value R h2 n U hU j t (set_val x)))
    (@current_value R h2 n U hU j ST t)%:E hChi).1 hIT.
  have hFactor : (fun x:UT=>chi x*pairing (eta x)
      (@current_test_value R h2 n U hU j t (set_val x))) = g.
    apply:funext=>x; by rewrite /g (@MultivectorDual.laws R X j (eta x)
      (@current_test_value R h2 n U hU j t (set_val x))).
  rewrite hFactor in hITotal.
  have hProduct:=@separated_product_integral R TT UT alpha beta hAlpha hBeta f g
    (@current_value R h2 1%N Time hTime 1%N I s)
    (@current_value R h2 n U hU j ST t) hIS hITotal.
  pose H z:=chi (D z).2*@MultivectorDual.evaluation R (R_n R (1+n)%N)
    (1+j)%N (zeta z)
    (@current_test_value R h2 (1+n)%N TimeU hTimeU (1+j)%N
      (Pure 1%N j s t) (set_val z)).
  have hComposed:is_measure_integral mu
      (partial_function_precompose J (real_total_integrand H))
      (@current_value R h2 1%N Time hTime 1%N I s*
        @current_value R h2 n U hU j ST t)%:E.
    apply:(@measure_integral_graph_equivalent R PT mu _ _ _ _ hProduct)=>z w.
    change (partial_function_graph (real_total_integrand (fun p:TT*UT=>f p.1*g p.2)) z w <->
      partial_function_graph (real_total_integrand H) (J z) w).
    rewrite !real_total_integrand_graph /H current_cartesian_domain_join_split
      current_cartesian_density_test_pairing /f /g.
    by rewrite mulrCA mulrA.
  have hOnProduct:=(@measure_bijection_integral_iff R PT CT mu lambda hm
    J D hBij (real_total_integrand H) _).1 hComposed.
  exact:EFin_inj (measure_integral_unique
    (time_product_halfspace_restriction_action (Pure 1%N j s t)) hOnProduct).
- move=>k l e hDegree s t.
  pose phi:=@current_test_degree_transport R h2 (1+n)%N TimeU hTimeU
    (k+l)%N (1+j)%N e (Pure k l s t).
  pose H z:=chi (D z).2*@MultivectorDual.evaluation R (R_n R (1+n)%N)
    (1+j)%N (zeta z)
    (@current_test_value R h2 (1+n)%N TimeU hTimeU (1+j)%N phi (set_val z)).
  have hComposed:is_measure_integral mu
      (partial_function_precompose J (real_total_integrand H)) (0:R)%:E.
    apply:(@measure_integral_graph_equivalent R PT mu _ _ _ _
      (@real_total_zero_integral R PT mu hm))=>z w.
    change (partial_function_graph (real_total_integrand (fun _:PT=>(0:R))) z w <->
      partial_function_graph (real_total_integrand H) (J z) w).
    rewrite !real_total_integrand_graph /H /phi
      (@current_cartesian_density_test_off_diagonal R h2 1%N n 1%N j
        Time U hTime hU xi eta k l e s t z hDegree) mulr0.
    by [].
  have hOnProduct:=(@measure_bijection_integral_iff R PT CT mu lambda hm
    J D hBij (real_total_integrand H) _).1 hComposed.
  exact:EFin_inj (measure_integral_unique
    (time_product_halfspace_restriction_action phi) hOnProduct).
Qed.
End CurrentTimeProductHalfspaceRestriction.
