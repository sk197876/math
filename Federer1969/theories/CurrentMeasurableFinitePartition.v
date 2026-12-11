(** Federer (1969), 4.1.32, p. 393: common cells
    refine the original current through its measurable
    restrictions. The finite partition may hold only almost
    everywhere for the original variation; boundaries need
    not be removed from the actual closed cells. Reuse
    the original measurable multiplier and finite signed
    integral laws from 4.1.7 and 2.4.4.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealMetricBackground
  Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentDomain CurrentSpaces
  CurrentEvaluation CurrentPointEvaluation CurrentIntegrationCriterion CurrentMultivectorDual
  MultivectorDualSealed NormalisedCurrentSealed CurrentMeasurableRestriction
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureIntegralUniqueness
  CharacteristicFunctionUP CharacteristicFunctionSealed
  RealSubsetCharacteristicIntegral SummableRealFunctionUP FiniteSignedRealIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [finite_partition_characteristic_sum]: on
    an original finite partition exactly one characteristic
    is one. This is the elementary finite identity used
    for common cells in Federer 4.1.32, p. 393,
    from the characteristic laws of 2.2.14, p. 70.
    An empty index family is allowed. *)
Lemma finite_partition_characteristic_sum (R:realType) (X:Type) (I:finType)
    (A:I->set X) (chi:I->X->R)
    (hChi:forall i,is_characteristic_function (A i) (chi i)) x:
  (exists i,A i x /\forall k,A k x->k = i)->\sum_i chi i x= 1.
Proof.
move=>[i [hi hUnique]].
have hSum : (\sum_k chi k x) = \sum_(k : I) (if k == i then (1:R) else 0).
  apply: eq_bigr=> k _; case hk : (k == i).
  - move/eqP: hk=> ->; exact (characteristic_on_set (hChi i) hi).
  - apply (@characteristic_off_set R X (A k) (chi k) (hChi k) x)=> hIn.
    by move: hk; rewrite (hUnique k hIn) eqxx.
by rewrite hSum -big_mkcond /= big_pred1_eq.
Qed.

Section CurrentMeasurableFinitePartition.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation UT:=(current_domain R n U).
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation action:=(@current_value R h2 n U hU m).
Variable T:C.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation eta:=(@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Local Notation hBase:=(normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT)).
Local Notation hm:=(distribution_representation_measure hBase).
Variable I:finType.
Variable A:I->set UT.
Hypothesis hA:forall i,measure_measurable mu (A i).
Local Notation S:=(fun i=>@current_measurable_restriction R h2 n m U hU T hT
  (A i) (hA i)).

(** Source for [current_measurable_finite_partition]: the
    actual current is the sum of its restrictions to
    finitely many cells which partition its original variation
    almost everywhere, supporting the last proposition of
    4.1.32, p. 393. No finite total mass,
    normality or common topological interior is assumed. *)
Theorem current_measurable_finite_partition:
  measure_almost_everywhere mu
    [set x|exists i,A i x /\forall k,A k x->k = i]->
  T=\sum_i S i.
Proof.
move=>hPartition;apply:(@current_values_extensional R h2 n m U hU)=>phi.
pose F x:=pairing (eta x)
  (@current_test_value R h2 n U hU m phi (set_val x)).
pose chi i:=@CharacteristicFunction.value R UT (A i).
have hChi i:is_characteristic_function (A i) (chi i):=
  @CharacteristicFunction.laws R UT (A i).
have hEach i:is_measure_integral mu
    (real_total_integrand (fun x=>chi i x*F x)) (action (S i) phi)%:E.
  exact:(@real_subset_characteristic_integral R UT mu (A i) (chi i) F
    (action (S i) phi)%:E (hChi i)).1
    (@current_measurable_restriction_action R h2 n m U hU T hT
      (A i) (hA i) phi).
have hSum:=@finite_signed_real_sum_integral R UT I mu hm (enum I)
  (fun i x=>(chi i x*F x:real_line_metric R)) (fun i=>action (S i) phi)
  (fun i _=>hEach i).
have hFunctions:(fun x:UT=>\sum_(i<-enum I) chi i x*F x)=
    (fun x:UT=>(\sum_i chi i x)*F x).
  apply:funext=>x; by rewrite big_enum mulr_suml.
rewrite hFunctions big_enum in hSum.
have hEqual:measure_almost_equal mu
    (real_total_integrand (fun x:UT=>(\sum_i chi i x)*F x))
    (real_total_integrand F).
  apply:(@measure_almost_everywhere_mono R UT mu hm _ _ _ hPartition)=>x hx.
  have hOne:=@finite_partition_characteristic_sum R UT I A chi hChi x hx.
  exists (F x)%:E;split;rewrite real_total_integrand_graph=>//.
  by rewrite hOne mul1r.
have hOriginal:=distribution_representation_action hBase phi.
change (is_measure_integral mu (real_total_integrand
  (fun x:UT=>@MultivectorDual.evaluation R X m (eta x)
    (@current_test_value R h2 n U hU m phi (set_val x))))
  (action T phi)%:E) in hOriginal.
have hEvaluated : (fun x:UT=>@MultivectorDual.evaluation R X m (eta x)
    (@current_test_value R h2 n U hU m phi (set_val x))) = F.
  apply: funext=>x; exact (@MultivectorDual.laws R X m (eta x)
    (@current_test_value R h2 n U hU m phi (set_val x))).
rewrite hEvaluated in hOriginal.
have hValues:(\sum_i action (S i) phi)=action T phi.
  exact:EFin_inj (measure_integral_unique
    (measure_integral_almost_equal hm hSum hEqual) hOriginal).
rewrite current_value_finite_sum.
exact (esym hValues).
Qed.
End CurrentMeasurableFinitePartition.
