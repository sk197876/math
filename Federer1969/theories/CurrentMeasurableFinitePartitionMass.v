(** Federer (1969), 4.1.32, p. 393: restrictions
    to a finite variation partition reconstruct both the
    actual current and its exact mass. Use the original
    current restriction and variation, with the earlier
    finite nonnegative integral law. Boundary overlaps may
    be null rather than empty.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology
  Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentMeasurableFinitePartition CurrentMassSealed CurrentMassRepresentation
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureUP MeasureSplit MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  MeasureIntegralUniqueness MeasureCharacteristicIntegral
  PartialFunctionBasic SummableRealFunctionUP TotalFiniteNonnegativeIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentMeasurableFinitePartitionMass.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Variable U:set (R_n R n).
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation UT:=(current_domain R n U).
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation M:=(@CurrentMass.value R h2 n m U hU).
Variable T:C.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation hBase:=(normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT)).
Local Notation hm:=(distribution_representation_measure hBase).
Variable I:finType.
Variable A:I->set UT.
Hypothesis hA:forall i,measure_measurable mu (A i).
Local Notation S:=(fun i=>@current_measurable_restriction R h2 n m U hU T hT
  (A i) (hA i)).

(** Source for [current_measurable_finite_partition_mass]:
    exact mass additivity of the original current on
    a finite measurable partition, supporting the last
    proposition of 4.1.32, p. 393. Empty families
    and infinite masses are retained. The almost-everywhere
    premise concerns the original ||T||, and imposes no
    unproved null-boundary assertion. *)
Theorem current_measurable_finite_partition_mass:
  measure_almost_everywhere mu
    [set x|exists i,A i x /\forall k,A k x->k = i]->
  T=\sum_i S i /\M T=(\sum_i M (S i))%E.
Proof.
move=>hPartition;split.
- exact:(@current_measurable_finite_partition R h2 n m U hU T hT I A hA hPartition).
- pose chi i:=@CharacteristicFunction.value R UT (A i).
  have hChi i:is_characteristic_function (A i) (chi i):=
    @CharacteristicFunction.laws R UT (A i).
  pose u i x:extended_real_line R:=(chi i x)%:E.
  have hNonnegative i x:(0<=u i x)%E.
    rewrite /u lee_fin;case:(pselect (A i x))=>hx.
    * by rewrite (characteristic_on_set (hChi i) hx) ler01.
    * by rewrite (characteristic_off_set (hChi i) hx) lexx.
  have hEach i:is_measure_integral mu (partial_function_total (u i)) (mu (A i)).
    have h:=@measure_characteristic_integral R UT mu hm (A i) (chi i)
      (hChi i) (hA i).
    apply:(@measure_integral_graph_equivalent R UT mu _ _ _ _ h)=>x y.
    exact:real_total_integrand_graph.
  have hSum:=@total_finite_nonnegative_integral R UT I mu hm u
    (fun i=>mu (A i)) hNonnegative hEach.
  have hEqual:measure_almost_equal mu
      (partial_function_total (fun x:UT=>(\sum_i u i x:extended_real_line R)))
      (partial_function_total (fun _:UT=>(1:R)%:E)).
    apply:(@measure_almost_everywhere_mono R UT mu hm _ _ _ hPartition)=>x hx.
    have hOne:=@finite_partition_characteristic_sum R UT I A chi hChi x hx.
    exists (1:R)%:E;split;last by [].
    change ((\sum_i (chi i x)%:E)= 1)%E.
    by rewrite sumEFin hOne.
  have hOneCharacteristic:is_characteristic_function (setT:set UT) (fun _=>(1:R)).
    constructor;first by move=>x _.
    by move=>x hOutside;exfalso;apply:hOutside.
  have hOneRaw:=@measure_characteristic_integral R UT mu hm setT
    (fun _=>(1:R)) hOneCharacteristic (measure_measurable_whole hm).
  have hOne:is_measure_integral mu
      (partial_function_total (fun _:UT=>(1:R)%:E)) (mu setT).
    apply:(@measure_integral_graph_equivalent R UT mu _ _ _ _ hOneRaw)=>x y.
    exact:real_total_integrand_graph.
  have hMeasureSum:(\sum_i mu (A i))%E=mu setT.
    exact:measure_integral_unique (measure_integral_almost_equal hm hSum hEqual) hOne.
  rewrite (@current_represented_mass_total R h2 n m U hU T hT) -hMeasureSum.
  apply:eq_bigr=>i _;symmetry.
  exact:(@current_measurable_restriction_mass R h2 n m U hU T hT (A i) (hA i)).
Qed.
End CurrentMeasurableFinitePartitionMass.
