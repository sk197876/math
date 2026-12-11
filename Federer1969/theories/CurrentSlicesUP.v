(** Federer (1969), 4.2.1, pp. 395–396: the literal plus and minus
    slices of a current under a real-valued continuous function.  The
    support and countable-level assertions use only the public measurable
    restriction, boundary, variation and support laws from 4.1.7. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions cardinality
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module ring.
From Federer Require Import LatticeL1ApproximationLaws IsotropyGroupTopology Hom RealMetricBackground
  RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  AlternatingForms AlternatingPairing CurrentDomain CurrentSpaces CurrentEvaluation
  CurrentPointEvaluation CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMultivectorDual MultivectorDualSealed AlternatingPairing PairingLinear
  LocalUniquenessExample CharacteristicFunctionUP CharacteristicFunctionSealed
  RealSubsetCharacteristicIntegral CharacteristicRadonLocalIntegral  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness
  MeasureIntegralAlmostEquality SummableRealFunctionUP
  SmoothFunctionSupport CurrentMeasurableMultiplierSupport
  CurrentMeasurableRestriction CurrentMeasurableRestrictionWhole CurrentRestrictionAlmostSets
  CurrentMeasurableFinitePartition CurrentBoundary CurrentBoundarySquared CurrentBoundarySupport
  CurrentTestExteriorDerivative
  CurrentSupportGeometry CurrentSupportLinearUnion CurrentSupportNegate
  CurrentMeasurableMultiplierSupport NormalCurrentsUP NormalCurrentLinear NormalCurrentBoundary
  NormalCurrentFlatMinimumPair SmoothCompactSet CurrentFlatNorm CurrentMassSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  MeasureDisjointSupport CountablyMeasurableUP CurrentDomainRadonSigmaFinite
  TopologicalBorel BorelRegularMeasureUP BorelFunctionBasic RadonMeasureUP RadonBorelRegularity
  CountableOrderIntervals.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports
  numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentMeasurableRestrictionPair.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R n U).
Variable T:@current_space R h2 n U hU m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Variables A B:set UT.
Hypothesis hA:measure_measurable mu A.
Hypothesis hB:measure_measurable mu B.

(** Source for [current_measurable_restriction_complement_pair]: the
    complementary restriction identity behind both equalities in Federer
    4.2.1, p. 395, using the finite-partition law of 4.1.7, p. 356. *)
Theorem current_measurable_restriction_complement_pair:
  (forall x,A x<->~B x)->
  T=@current_measurable_restriction R h2 n m U hU T hT A hA+
    @current_measurable_restriction R h2 n m U hU T hT B hB.
Proof.
move=>hPartition.
pose F:bool->set UT:=fun b=>if b then A else B.
have hF b:measure_measurable mu (F b) by case:b.
have hAlmost:measure_almost_everywhere mu
    [set x|exists i,F i x /\forall k,F k x->k = i].
  have hm:=distribution_representation_measure
    (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 n m U hU T hT)).
  apply:(@measure_almost_everywhere_mono R UT mu hm setT _ _
    (measure_almost_everywhere_true hm))=>x _.
  case:(pselect (A x))=>hx.
  - exists true;split;first exact:hx.
    case=>//hBx;exfalso;exact:((hPartition x).1 hx hBx).
  - exists false;split.
    + case:(pselect (B x))=>hBx=>//.
      exfalso;exact:hx((hPartition x).2 hBx).
    + case=>//hAx;exfalso;exact:(hx hAx).
have hSum:=@current_measurable_finite_partition R h2 n m U hU T hT bool F hF hAlmost.
have hTrue:hF true=hA:=Prop_irrelevance _ _.
have hFalse:hF false=hB:=Prop_irrelevance _ _.
by rewrite big_bool /F hTrue hFalse in hSum.
Qed.
End CurrentMeasurableRestrictionPair.

Section CurrentMeasurableRestrictionTests.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT:=(current_domain R n U).
Variable T:@current_space R h2 n U hU m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation eta:=(@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Variable A:set UT.
Hypothesis hA:measure_measurable mu A.

(** Source for [current_measurable_restriction_test_inside]: a compact
    test supported inside the restricting set has the same action before
    and after restriction.  This is the local restriction law needed for
    the support assertion in Federer 4.2.1, p. 395, by 4.1.7, p. 356. *)
Theorem current_measurable_restriction_test_inside phi:
  (forall z:UT,@current_test_support R h2 n m U hU phi (set_val z)->A z)->
  @current_value R h2 n U hU m
    (@current_measurable_restriction R h2 n m U hU T hT A hA) phi=
  @current_value R h2 n U hU m T phi.
Proof.
move=>hInside.
pose hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
pose hm:=distribution_representation_measure hBase.
pose chi:=@CharacteristicFunction.value R UT A.
pose hChi:=@CharacteristicFunction.laws R UT A.
pose F x:=pairing (eta x) (@current_test_value R h2 n U hU m phi (set_val x)).
have hSubset:=@current_measurable_restriction_action R h2 n m U hU T hT A hA phi.
have hIntegral:=(@real_subset_characteristic_integral R UT mu A chi F _ hChi).1 hSubset.
have hOriginal:=distribution_representation_action hBase phi.
change (is_measure_integral mu (real_total_integrand
  (fun x:UT=>@MultivectorDual.evaluation R X m (eta x)
    (@current_test_value R h2 n U hU m phi (set_val x))))
  (@current_value R h2 n U hU m T phi)%:E) in hOriginal.
have hEvaluated:(fun x:UT=>@MultivectorDual.evaluation R X m (eta x)
    (@current_test_value R h2 n U hU m phi (set_val x)))=F.
  apply:funext=>x;exact:(@MultivectorDual.laws R X m (eta x)
    (@current_test_value R h2 n U hU m phi (set_val x))).
rewrite hEvaluated in hOriginal.
refine (EFin_inj (measure_integral_unique (measure_integral_almost_equal hm hIntegral _) hOriginal)).
  apply:(@measure_almost_everywhere_mono R UT mu hm setT _ _
    (measure_almost_everywhere_true hm))=>z _.
  case:(pselect (A z))=>hz.
  - exists (F z)%:E;split;rewrite real_total_integrand_graph=>//.
    by rewrite /chi (characteristic_on_set hChi hz) mul1r.
  - have hZero:@current_test_value R h2 n U hU m phi (set_val z)=0.
      apply:contrapT=>hNonzero;apply:hz;apply:hInside.
      split;first exact:set_valP z.
      exact:(@subset_closure XT _ (set_val z) hNonzero).
    have hFZero:F z=0 by rewrite /F hZero -pairing_rightE linear0.
    exists (0:R)%:E;split;rewrite real_total_integrand_graph=>//.
    by rewrite /chi (characteristic_off_set hChi hz) hFZero mulr0.
    by rewrite hFZero.
Qed.

(** Source for [current_measurable_restriction_test_outside]: a compact
    test supported outside the restricting set has zero restricted action.
    This gives the other one-sided annihilation for Federer 4.2.1, p. 395. *)
Theorem current_measurable_restriction_test_outside phi:
  (forall z:UT,@current_test_support R h2 n m U hU phi (set_val z)->~A z)->
  @current_value R h2 n U hU m
    (@current_measurable_restriction R h2 n m U hU T hT A hA) phi=0.
Proof.
move=>hOutside.
pose hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
pose hm:=distribution_representation_measure hBase.
pose chi:=@CharacteristicFunction.value R UT A.
pose hChi:=@CharacteristicFunction.laws R UT A.
pose F x:=pairing (eta x) (@current_test_value R h2 n U hU m phi (set_val x)).
have hSubset:=@current_measurable_restriction_action R h2 n m U hU T hT A hA phi.
have hIntegral:=(@real_subset_characteristic_integral R UT mu A chi F _ hChi).1 hSubset.
refine (EFin_inj (measure_integral_unique (measure_integral_almost_equal hm hIntegral _) (@real_total_zero_integral R UT mu hm))).
  apply:(@measure_almost_everywhere_mono R UT mu hm setT _ _
    (measure_almost_everywhere_true hm))=>z _.
  case:(pselect (A z))=>hz.
  - have hZero:@current_test_value R h2 n U hU m phi (set_val z)=0.
      apply:contrapT=>hNonzero;apply:(hOutside z);last exact:hz.
      split;first exact:set_valP z.
      exact:(@subset_closure XT _ (set_val z) hNonzero).
    have hFZero:F z=0 by rewrite /F hZero -pairing_rightE linear0.
    exists (0:R)%:E;split;rewrite real_total_integrand_graph=>//.
    by rewrite hFZero mulr0.
  - exists (0:R)%:E;split;rewrite real_total_integrand_graph=>//.
    by rewrite /chi (characteristic_off_set hChi hz) mul0r.
Qed.

(** Source for [current_measurable_restriction_support_subset]: the
    support of a measurable restriction is contained in the original
    current support, supporting Federer 4.2.1, p. 395, by the public
    bounded-measurable-multiplier locality law of 4.1.7, pp. 355–356. *)
Theorem current_measurable_restriction_support_subset:
  @current_support R h2 n U hU m
    (@current_measurable_restriction R h2 n m U hU T hT A hA) `<=`
  @current_support R h2 n U hU m T.
Proof.
exact:(@current_measurable_multiplier_support_subset R h2 n m m U hU R^o
  (fun a:R^o=>`|a|) (@scalar_absolute_value_norm R) (@scalar_norm_separable R)
  (fun z a=>a*:z) (@current_density_scalar_multiplication_bounded R h2 n m)
  T hT (@CharacteristicFunction.value R UT A)
  (@characteristic_radon_locally_summable R UT mu
    (distribution_representation_measure
      (normalised_distribution_representation_laws
        (@NormalisedCurrent.laws R h2 n m U hU T hT)))
    (distribution_representation_radon
      (normalised_distribution_representation_laws
        (@NormalisedCurrent.laws R h2 n m U hU T hT)))
    A (@CharacteristicFunction.value R UT A)
    (@CharacteristicFunction.laws R UT A) hA)).
Qed.
End CurrentMeasurableRestrictionTests.

(** Source for [measure_countably_measurable_disjoint_fibres_countable]:
    the countable-level assertion in Federer 4.2.1, p. 395, reduced to the
    disjoint-positive-measure theorem of 2.1.6(2), p. 59, on every member
    of a countable finite-measure cover.  Infinite total measure, empty
    fibres and the real line are retained without special conventions. *)
Theorem measure_countably_measurable_disjoint_fibres_countable
    (R:realType) (X:choiceType) (mu:set X->\bar R)
    (hm:is_measure mu) (u:X->R):
  (forall r,measure_measurable mu [set x|u x=r])->
  measure_countably_measurable mu setT->
  countable [set r|(0<mu [set x|u x=r])%E].
Proof.
move=>hFibre [C [hC [hCover hCData]]].
pose L (r:R):=[set x|u x=r].
pose Piece (B:set X):=[set r|(0<mu (B `&` L r))%E].
have hPiece B:C B->countable (Piece B).
  move=>hB.
  have hSubset r:setT r->(B `&` L r) `<=` B by move=>_ x[hx _];exact:hx.
  have hMeasurable r:setT r->measure_measurable mu (B `&` L r).
    move=>_;exact:(@measure_measurable_intersection R X mu hm B (L r)
      (hCData B hB).1 (hFibre r)).
  have hDisjoint r s:setT r->setT s->r<>s->
      (B `&` L r) `&` (B `&` L s)=set0.
    move=>_ _ hrs;apply/seteqP;split;last by move=>x[].
    move=>x[[_ hxr] [_ hxs]];exfalso;apply:hrs;by rewrite -hxr -hxs.
  have hCount:=@measure_disjoint_positive_countable R X R mu hm B setT
    (fun r=>B `&` L r) (hCData B hB).2 hSubset hMeasurable hDisjoint.
  by rewrite setTI in hCount.
have hSubset:[set r|(0<mu (L r))%E] `<=` \bigcup_(B in C) Piece B.
  move=>r hr.
  have hExists:exists B,C B /\ (0<mu (B `&` L r))%E.
    apply:contrapT=>hNone.
    have hZero B:C B->mu (B `&` L r)=0.
      move=>hB;apply/eqP;rewrite eq_le (measure_nonnegative hm) andbT leNgt.
      apply/negP=>hPositive;apply:hNone;exists B;by split.
    have hSet:L r=\bigcup_(B in C) (B `&` L r).
      apply/seteqP;split=>x.
      - move=>hx;have hxT:setT x:=Logic.I.
        rewrite hCover in hxT;move:hxT=>[B hB hxB].
        exists B=>//;by split.
      - by move=>[B hB [_ hx]].
    have hNull:=@measure_null_countable_union R X [the choiceType of set X]
      mu hm C (fun B=>B `&` L r) hC hZero.
    have hLevelZero:mu (L r)=0 by rewrite hSet hNull.
    have hPositive:(0<mu (L r))%E:=hr.
    by rewrite hLevelZero ltxx in hPositive.
  move:hExists=>[B [hB hPositive]];exists B=>//;exact:hPositive.
have hUnion:countable (\bigcup_(B in C) Piece B).
  apply:bigcup_countable hC _=>B hB;exact:hPiece hB.
exact:sub_countable (subset_card_le hSubset) hUnion.
Qed.

Section CurrentComplementBoundary.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R n U).
Variable T:@current_space R h2 n U hU m.+1.
Hypothesis hT:@is_integration_representable_current R h2 n m.+1 U hU T.
Hypothesis hBT:@is_integration_representable_current R h2 n m U hU
  (@current_boundary R h2 n m U hU T).
Variables A B:set UT.
Hypothesis hAT:measure_measurable (@NormalisedCurrent.measure R h2 n m.+1 U hU T hT) A.
Hypothesis hBTSet:measure_measurable (@NormalisedCurrent.measure R h2 n m.+1 U hU T hT) B.
Hypothesis hABoundary:measure_measurable (@NormalisedCurrent.measure R h2 n m U hU
  (@current_boundary R h2 n m U hU T) hBT) A.
Hypothesis hBBoundary:measure_measurable (@NormalisedCurrent.measure R h2 n m U hU
  (@current_boundary R h2 n m U hU T) hBT) B.

(** Source for [current_complement_boundary_difference]: the algebraic
    equivalence of complementary superlevel and sublevel forms in Federer
    4.2.1, p. 395.  Both sides are the printed measurable restrictions;
    no exterior product with du is introduced. *)
Theorem current_complement_boundary_difference:
  (forall x,A x<->~B x)->
  @current_measurable_restriction R h2 n m U hU
    (@current_boundary R h2 n m U hU T) hBT A hABoundary-
  @current_boundary R h2 n m U hU
    (@current_measurable_restriction R h2 n m.+1 U hU T hT A hAT)=
  @current_boundary R h2 n m U hU
    (@current_measurable_restriction R h2 n m.+1 U hU T hT B hBTSet)-
  @current_measurable_restriction R h2 n m U hU
    (@current_boundary R h2 n m U hU T) hBT B hBBoundary.
Proof.
move=>hPartition.
pose bd:=@current_boundary R h2 n m U hU.
pose TA:=@current_measurable_restriction R h2 n m.+1 U hU T hT A hAT.
pose TB:=@current_measurable_restriction R h2 n m.+1 U hU T hT B hBTSet.
pose BA:=@current_measurable_restriction R h2 n m U hU (bd T) hBT A hABoundary.
pose BB:=@current_measurable_restriction R h2 n m U hU (bd T) hBT B hBBoundary.
have hPartT:T=TA+TB:=@current_measurable_restriction_complement_pair
  R h2 n m.+1 U hU T hT A B hAT hBTSet hPartition.
have hPartB:bd T=BA+BB:=@current_measurable_restriction_complement_pair
  R h2 n m U hU (bd T) hBT A B hABoundary hBBoundary hPartition.
have hPartBoundary:=congr1 bd hPartT.
rewrite linearD in hPartBoundary.
have hSmallB:=congr1 (fun Z:@current_space R h2 n U hU m=>Z-BB) hPartB.
rewrite addrK in hSmallB.
have hBA:BA=bd T-BB:=esym hSmallB.
have hSmallT:=congr1 (fun Z:@current_space R h2 n U hU m=>Z-bd TB) hPartBoundary.
rewrite addrK in hSmallT.
have hBTA:bd TA=bd T-bd TB:=esym hSmallT.
change (BA-bd TA=bd TB-BB).
rewrite hBA hBTA.
by rewrite opprB addrC subrKA.
Qed.
End CurrentComplementBoundary.

Section CurrentSlices.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation XT:=(real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT:=(current_domain R n U).
Local Notation C:=(fun k=>@current_space R h2 n U hU k).
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).

(** Source for [current_slice_level]: the exact level set u^{-1}{r} in
    Federer 4.2.1, p. 395, transported to the original current domain. *)
Definition current_slice_level (r:R):set UT:=[set x|u (set_val x)=r].

(** Source for [current_slice_strict_superlevel]: the exact set {u>r} in
    the first expression for <T,u,r+>, Federer 4.2.1, p. 395. *)
Definition current_slice_strict_superlevel (r:R):set UT:=[set x|r<u (set_val x)].

(** Source for [current_slice_closed_sublevel]: the exact set {u<=r} in
    the second expression for <T,u,r+>, Federer 4.2.1, p. 395. *)
Definition current_slice_closed_sublevel (r:R):set UT:=[set x|u (set_val x)<=r].

(** Source for [current_slice_strict_sublevel]: the exact set {u<r} in
    the first expression for <T,u,r->, Federer 4.2.1, p. 395. *)
Definition current_slice_strict_sublevel (r:R):set UT:=[set x|u (set_val x)<r].

(** Source for [current_slice_closed_superlevel]: the exact set {u>=r} in
    the second expression for <T,u,r->, Federer 4.2.1, p. 395. *)
Definition current_slice_closed_superlevel (r:R):set UT:=[set x|r<=u (set_val x)].

(** Source for [current_slice_composed_continuous]: continuity of u on the
    actual current domain in Federer 4.2.1, p. 395, including the empty
    domain and the real-line convention, by the subspace inclusion. *)
Theorem current_slice_composed_continuous:
  continuous ((fun x:UT=>u (set_val x)):UT->real_line_metric R).
Proof.
move=>x;apply:(@continuous_comp UT XT (real_line_metric R) set_val u x).
+ exact:(@set_type_val_continuous XT U x).
+ exact:hu (set_val x).
Qed.

(** Source for [current_slice_borel_set_measurable]: every Borel subset of
    the current domain is measurable for a represented current variation,
    supporting all four side restrictions in Federer 4.2.1, p. 395, by
    4.1.7, p. 358, and 2.2.14, p. 70. *)
Theorem current_slice_borel_set_measurable k (T:C k)
    (hT:@is_integration_representable_current R h2 n k U hU T)
    (A:set UT):
  borel_set A->measure_measurable (@NormalisedCurrent.measure R h2 n k U hU T hT) A.
Proof.
move=>hA.
pose hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n k U hU T hT).
pose hm:=distribution_representation_measure hBase.
pose hr:=distribution_representation_radon hBase.
exact:(@borel_regular_borel_measurable R UT _ hm (radon_borel_regular hm hr) A hA).
Qed.

(** Source for [current_slice_borel_preimage_measurable]: all Borel
    sublevel, superlevel and level sets used in Federer 4.2.1, p. 395,
    are measurable for every represented current variation, by continuity
    and the Radon Borel-regularity laws of 4.1.7, p. 358. *)
Theorem current_slice_borel_preimage_measurable k (T:C k)
    (hT:@is_integration_representable_current R h2 n k U hU T)
    (V:set (real_line_metric R)):
  borel_set V->
  measure_measurable (@NormalisedCurrent.measure R h2 n k U hU T hT)
    ((fun x:UT=>u (set_val x)) @^-1` V).
Proof.
move=>hV.
pose hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n k U hU T hT).
pose hm:=distribution_representation_measure hBase.
pose hr:=distribution_representation_radon hBase.
have hComposite:continuous ((fun x:UT=>u (set_val x)):UT->real_line_metric R).
  move=>x;apply:(@continuous_comp UT XT (real_line_metric R) set_val u x).
  + exact:(@set_type_val_continuous XT U x).
  + exact:hu (set_val x).
exact:(@borel_regular_borel_measurable R UT _ hm (radon_borel_regular hm hr)
  _ (@borel_function_preimage UT (real_line_metric R) _
    (continuous_borel_function hComposite) V hV)).
Qed.

(** Source for [current_slice_strict_superlevel_measurable]: measurability
    of {u>r} in Federer 4.2.1, p. 395, from 2.2.14, p. 70. *)
Theorem current_slice_strict_superlevel_measurable k (T:C k)
    (hT:@is_integration_representable_current R h2 n k U hU T) r:
  measure_measurable (@NormalisedCurrent.measure R h2 n k U hU T hT)
    (current_slice_strict_superlevel r).
Proof.
have hOpen:open (current_slice_strict_superlevel r).
  change (open ((fun x:UT=>u (set_val x)) @^-1` [set t:R|r<t])).
  exact ((@continuousP UT (real_line_metric R) _).1 current_slice_composed_continuous _
    (@open_gt R r)).
exact:(current_slice_borel_set_measurable hT (open_borel_set hOpen)).
Qed.

(** Source for [current_slice_closed_sublevel_measurable]: measurability
    of {u<=r} in Federer 4.2.1, p. 395, from 2.2.14, p. 70. *)
Theorem current_slice_closed_sublevel_measurable k (T:C k)
    (hT:@is_integration_representable_current R h2 n k U hU T) r:
  measure_measurable (@NormalisedCurrent.measure R h2 n k U hU T hT)
    (current_slice_closed_sublevel r).
Proof.
have hClosed:closed (current_slice_closed_sublevel r).
  change (closed ((fun x:UT=>u (set_val x)) @^-1` [set t:R|t<=r])).
  exact ((@continuous_closedP UT (real_line_metric R) _).1 current_slice_composed_continuous _
    (@closed_le R r)).
exact:(current_slice_borel_set_measurable hT (closed_borel_set hClosed)).
Qed.

(** Source for [current_slice_strict_sublevel_measurable]: measurability
    of {u<r} in Federer 4.2.1, p. 395, from 2.2.14, p. 70. *)
Theorem current_slice_strict_sublevel_measurable k (T:C k)
    (hT:@is_integration_representable_current R h2 n k U hU T) r:
  measure_measurable (@NormalisedCurrent.measure R h2 n k U hU T hT)
    (current_slice_strict_sublevel r).
Proof.
have hOpen:open (current_slice_strict_sublevel r).
  change (open ((fun x:UT=>u (set_val x)) @^-1` [set t:R|t<r])).
  exact ((@continuousP UT (real_line_metric R) _).1 current_slice_composed_continuous _
    (@open_lt R r)).
exact:(current_slice_borel_set_measurable hT (open_borel_set hOpen)).
Qed.

(** Source for [current_slice_closed_superlevel_measurable]: measurability
    of {u>=r} in Federer 4.2.1, p. 395, from 2.2.14, p. 70. *)
Theorem current_slice_closed_superlevel_measurable k (T:C k)
    (hT:@is_integration_representable_current R h2 n k U hU T) r:
  measure_measurable (@NormalisedCurrent.measure R h2 n k U hU T hT)
    (current_slice_closed_superlevel r).
Proof.
have hClosed:closed (current_slice_closed_superlevel r).
  change (closed ((fun x:UT=>u (set_val x)) @^-1` [set t:R|r<=t])).
  exact ((@continuous_closedP UT (real_line_metric R) _).1 current_slice_composed_continuous _
    (@closed_ge R r)).
exact:(current_slice_borel_set_measurable hT (closed_borel_set hClosed)).
Qed.

(** Source for [current_slice_level_measurable]: measurability of
    u^{-1}{r} in Federer 4.2.1, p. 395, from 2.2.14, p. 70. *)
Theorem current_slice_level_measurable k (T:C k)
    (hT:@is_integration_representable_current R h2 n k U hU T) r:
  measure_measurable (@NormalisedCurrent.measure R h2 n k U hU T hT)
    (current_slice_level r).
Proof.
have hClosed:closed (current_slice_level r).
  change (closed ((fun x:UT=>u (set_val x)) @^-1` [set r])).
  apply:((@continuous_closedP UT (real_line_metric R) _).1 current_slice_composed_continuous).
  apply:accessible_closed_set1;apply:hausdorff_accessible;exact:metric_hausdorff.
exact:(current_slice_borel_set_measurable hT (closed_borel_set hClosed)).
Qed.

Variable T:C m.+1.
Hypothesis hT:@is_integration_representable_current R h2 n m.+1 U hU T.
Hypothesis hBT:@is_integration_representable_current R h2 n m U hU
  (@current_boundary R h2 n m U hU T).

(** Source for [current_slice_plus]: the first displayed expression for
    <T,u,r+> in Federer 4.2.1, p. 395, literally
    (dT) restrict {u>r} - d(T restrict {u>r}). *)
Definition current_slice_plus (r:R):C m:=
  @current_measurable_restriction R h2 n m U hU
    (@current_boundary R h2 n m U hU T) hBT
    (current_slice_strict_superlevel r)
    (current_slice_strict_superlevel_measurable hBT r)-
  @current_boundary R h2 n m U hU
    (@current_measurable_restriction R h2 n m.+1 U hU T hT
      (current_slice_strict_superlevel r)
      (current_slice_strict_superlevel_measurable hT r)).

(** Source for [current_slice_minus]: the first displayed expression for
    <T,u,r-> in Federer 4.2.1, p. 395, literally
    d(T restrict {u<r}) - (dT) restrict {u<r}. *)
Definition current_slice_minus (r:R):C m:=
  @current_boundary R h2 n m U hU
    (@current_measurable_restriction R h2 n m.+1 U hU T hT
      (current_slice_strict_sublevel r)
      (current_slice_strict_sublevel_measurable hT r))-
  @current_measurable_restriction R h2 n m U hU
    (@current_boundary R h2 n m U hU T) hBT
    (current_slice_strict_sublevel r)
    (current_slice_strict_sublevel_measurable hBT r).

(** Source for [current_slice_plus_closed_sublevel_form]: the second
    displayed expression for <T,u,r+> in Federer 4.2.1, p. 395,
    d(T restrict {u<=r}) - (dT) restrict {u<=r}. *)
Theorem current_slice_plus_closed_sublevel_form r:
  current_slice_plus r=
  @current_boundary R h2 n m U hU
    (@current_measurable_restriction R h2 n m.+1 U hU T hT
      (current_slice_closed_sublevel r)
      (current_slice_closed_sublevel_measurable hT r))-
  @current_measurable_restriction R h2 n m U hU
    (@current_boundary R h2 n m U hU T) hBT
    (current_slice_closed_sublevel r)
    (current_slice_closed_sublevel_measurable hBT r).
Proof.
have hComplement x:current_slice_strict_superlevel r x<->~current_slice_closed_sublevel r x.
  change ((r<u (set_val x))<->~(u (set_val x)<=r)).
  rewrite ltNge.
  split;first by move/negP.
  by move=>h;apply/negP.
exact:(@current_complement_boundary_difference R h2 n m U hU T hT hBT
  (current_slice_strict_superlevel r) (current_slice_closed_sublevel r)
  (current_slice_strict_superlevel_measurable hT r)
  (current_slice_closed_sublevel_measurable hT r)
  (current_slice_strict_superlevel_measurable hBT r)
  (current_slice_closed_sublevel_measurable hBT r) hComplement).
Qed.

(** Source for [current_slice_minus_closed_superlevel_form]: the second
    displayed expression for <T,u,r-> in Federer 4.2.1, p. 395,
    (dT) restrict {u>=r} - d(T restrict {u>=r}). *)
Theorem current_slice_minus_closed_superlevel_form r:
  current_slice_minus r=
  @current_measurable_restriction R h2 n m U hU
    (@current_boundary R h2 n m U hU T) hBT
    (current_slice_closed_superlevel r)
    (current_slice_closed_superlevel_measurable hBT r)-
  @current_boundary R h2 n m U hU
    (@current_measurable_restriction R h2 n m.+1 U hU T hT
      (current_slice_closed_superlevel r)
      (current_slice_closed_superlevel_measurable hT r)).
Proof.
have hComplement x:current_slice_strict_sublevel r x<->~current_slice_closed_superlevel r x.
  change ((u (set_val x)<r)<->~(r<=u (set_val x))).
  rewrite ltNge.
  split;first by move/negP.
  by move=>h;apply/negP.
have hDual:=@current_complement_boundary_difference R h2 n m U hU T hT hBT
  (current_slice_strict_sublevel r) (current_slice_closed_superlevel r)
  (current_slice_strict_sublevel_measurable hT r)
  (current_slice_closed_superlevel_measurable hT r)
  (current_slice_strict_sublevel_measurable hBT r)
  (current_slice_closed_superlevel_measurable hBT r) hComplement.
have hNeg:=congr1 (fun Z:C m=>-Z) hDual.
by rewrite !opprB in hNeg.
Qed.

(** Source for [current_slice_plus_eq_minus_of_null_levels]: the "hence"
    clause in Federer 4.2.1, p. 395.  If ||T|| and ||dT|| both vanish on
    u^{-1}{r}, the strict and closed superlevel restrictions agree almost
    everywhere, and therefore <T,u,r+>=<T,u,r-> exactly. *)
Theorem current_slice_plus_eq_minus_of_null_levels r:
  @NormalisedCurrent.measure R h2 n m.+1 U hU T hT (current_slice_level r)=0->
  @NormalisedCurrent.measure R h2 n m U hU
    (@current_boundary R h2 n m U hU T) hBT (current_slice_level r)=0->
  current_slice_plus r=current_slice_minus r.
Proof.
move=>hNullT hNullB.
pose muT:=@NormalisedCurrent.measure R h2 n m.+1 U hU T hT.
pose muB:=@NormalisedCurrent.measure R h2 n m U hU
  (@current_boundary R h2 n m U hU T) hBT.
have hmT:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU T hT)).
have hmB:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU
      (@current_boundary R h2 n m U hU T) hBT)).
have hAlmost (mu:set UT->\bar R) (hm:is_measure mu):
    mu (current_slice_level r)=0->
    measure_almost_everywhere mu
      [set x|current_slice_strict_superlevel r x<->current_slice_closed_superlevel r x].
  move=>hNull.
  apply:(@measure_null_subset R UT mu hm
    (~` [set x|current_slice_strict_superlevel r x<->current_slice_closed_superlevel r x])
    (current_slice_level r) _ hNull).
  move=>x hDifferent.
  case:(ltgtP (u (set_val x)) r)=>[hlt|hgt|heq];last exact:heq.
  - exfalso;apply:hDifferent;split=>h.
    + have:=lt_trans h hlt;by rewrite ltxx.
    + have:=le_lt_trans h hlt;by rewrite ltxx.
  - exfalso;apply:hDifferent;split=>[_|_];[exact:ltW hgt|exact:hgt].
have hCurrent:=@current_measurable_restriction_almost_sets R h2 n m.+1 U hU T hT
  (current_slice_strict_superlevel r) (current_slice_closed_superlevel r)
  (current_slice_strict_superlevel_measurable hT r)
  (current_slice_closed_superlevel_measurable hT r) (hAlmost muT hmT hNullT).
have hBoundary:=@current_measurable_restriction_almost_sets R h2 n m U hU
  (@current_boundary R h2 n m U hU T) hBT
  (current_slice_strict_superlevel r) (current_slice_closed_superlevel r)
  (current_slice_strict_superlevel_measurable hBT r)
  (current_slice_closed_superlevel_measurable hBT r) (hAlmost muB hmB hNullB).
rewrite current_slice_minus_closed_superlevel_form.
by rewrite /current_slice_plus hCurrent hBoundary.
Qed.

(** Source for [current_slice_countable_exceptional_levels]: the countable
    exceptional real levels in Federer 4.2.1, p. 395.  Outside this set,
    both ||T|| and ||dT|| vanish on u^{-1}{r}; countable finite-measure
    covers of the actual current domain supply 2.1.6(2), p. 59. *)
Theorem current_slice_countable_exceptional_levels:
  exists E:set R,countable E /\
    forall r,(~`E) r->
      @NormalisedCurrent.measure R h2 n m.+1 U hU T hT (current_slice_level r)=0 /\
      @NormalisedCurrent.measure R h2 n m U hU
        (@current_boundary R h2 n m U hU T) hBT (current_slice_level r)=0.
Proof.
pose muT:=@NormalisedCurrent.measure R h2 n m.+1 U hU T hT.
pose muB:=@NormalisedCurrent.measure R h2 n m U hU
  (@current_boundary R h2 n m U hU T) hBT.
pose ET:set R:=[set r|(0<muT (current_slice_level r))%E].
pose EB:set R:=[set r|(0<muB (current_slice_level r))%E].
have hmT:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU T hT)).
have hrT:=distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU T hT)).
have hmB:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU
      (@current_boundary R h2 n m U hU T) hBT)).
have hrB:=distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU
      (@current_boundary R h2 n m U hU T) hBT)).
have hCountT:countable ET.
  exact:(@measure_countably_measurable_disjoint_fibres_countable R UT muT hmT
    (fun x=>u (set_val x)) (current_slice_level_measurable hT)
    (@current_domain_radon_countably_measurable R n U hU muT hmT hrT)).
have hCountB:countable EB.
  exact:(@measure_countably_measurable_disjoint_fibres_countable R UT muB hmB
    (fun x=>u (set_val x)) (current_slice_level_measurable hBT)
    (@current_domain_radon_countably_measurable R n U hU muB hmB hrB)).
pose E:set R:=\bigcup_(b in @setT bool) (if b then ET else EB).
have hCountE:countable E.
  apply:bigcup_countable;first exact:countableP.
  by case=>_;[exact:hCountT|exact:hCountB].
exists E;split;first exact:hCountE.
move=>r hr.
have hnT:~ET r.
  move=>hPositive;apply:hr;exists true=>//;exact:hPositive.
have hnB:~EB r.
  move=>hPositive;apply:hr;exists false=>//;exact:hPositive.
split.
- apply/eqP;rewrite eq_le (measure_nonnegative hmT) andbT leNgt;exact/negP.
- apply/eqP;rewrite eq_le (measure_nonnegative hmB) andbT leNgt;exact/negP.
Qed.

(** Source for [current_slice_plus_support_current]: the slice plus of
    Federer 4.2.1, p. 395, is supported in spt T.  Restriction and boundary
    supports are composed through the ordinary current-support calculus;
    no positivity, compactness or null-level premise is required. *)
Theorem current_slice_plus_support_current r:
  @current_support R h2 n U hU m (current_slice_plus r) `<=`
    @current_support R h2 n U hU m.+1 T.
Proof.
pose A:=current_slice_strict_superlevel r.
pose TG:=@current_measurable_restriction R h2 n m.+1 U hU T hT A
  (current_slice_strict_superlevel_measurable hT r).
pose BG:=@current_measurable_restriction R h2 n m U hU
  (@current_boundary R h2 n m U hU T) hBT A
  (current_slice_strict_superlevel_measurable hBT r).
pose BTG:=@current_boundary R h2 n m U hU TG.
move=>x hx.
have hSlice:current_slice_plus r = 1*:BG+(-BTG) by rewrite scale1r.
have hUnion:=@current_support_linear_union R h2 n m U hU 1 BG (-BTG).
rewrite hSlice in hx.
case:(hUnion x hx)=>hSide.
- have hRestricted:@current_support R h2 n U hU m
      (@current_boundary R h2 n m U hU T) x:=
    @current_measurable_restriction_support_subset R h2 n m U hU
      (@current_boundary R h2 n m U hU T) hBT A
      (current_slice_strict_superlevel_measurable hBT r) x hSide.
  exact:(@current_boundary_support_subset R h2 n m U hU T x hRestricted).
- rewrite current_support_negate in hSide.
  have hRestricted:@current_support R h2 n U hU m.+1 TG x:=
    @current_boundary_support_subset R h2 n m U hU TG x hSide.
  exact:(@current_measurable_restriction_support_subset R h2 n m.+1 U hU T hT A
    (current_slice_strict_superlevel_measurable hT r) x hRestricted).
Qed.

(** Source for [current_slice_plus_support_subset]: the first support bound
    asserted for every real r in Federer 4.2.1, p. 395, literally
    spt<T,u,r+> subset u^{-1}{r} intersect spt T.  The one-sided open
    neighbourhoods are obtained from continuity; no mass estimate or later
    approximation argument of 4.2.1 is assumed. *)
Theorem current_slice_plus_support_subset r:
  @current_support R h2 n U hU m (current_slice_plus r) `<=`
    [set x|u x=r] `&` @current_support R h2 n U hU m.+1 T.
Proof.
pose A:=current_slice_strict_superlevel r.
pose TG:=@current_measurable_restriction R h2 n m.+1 U hU T hT A
  (current_slice_strict_superlevel_measurable hT r).
pose BG:=@current_measurable_restriction R h2 n m U hU
  (@current_boundary R h2 n m U hU T) hBT A
  (current_slice_strict_superlevel_measurable hBT r).
pose d:=@current_test_exterior_derivative R h2 n m U hU.
move=>x hx;split;last exact:(current_slice_plus_support_current (r:=r) hx).
case:(ltgtP (u x) r)=>[hlt|hgt|heq];last exact:heq.
- exfalso;apply:hx.2;exists [set y|u y<r];split;last exact:hlt.
  split.
  + exact ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_lt R r)).
  + move=>phi hPhi.
    have hFirst:@current_value R h2 n U hU m BG phi=0.
      apply:current_measurable_restriction_test_outside=>z hz.
      have hLower:u (set_val z)<r:=hPhi _ hz.
      move=>hUpper;have:=lt_trans hUpper hLower;by rewrite ltxx.
    have hSecond:@current_value R h2 n U hU m.+1 TG (@current_test_exterior_derivative R h2 n m U hU phi)=0.
      apply:current_measurable_restriction_test_outside=>z hz.
      have hLower:u (set_val z)<r.
        apply:(hPhi _);exact:(@current_test_exterior_support_subset R h2 n m U hU phi (set_val z) hz).
      move=>hUpper;have:=lt_trans hUpper hLower;by rewrite ltxx.
    rewrite /current_slice_plus -!current_point_evaluation_values !linearB.
    change (@current_value R h2 n U hU m BG phi-
      @current_value R h2 n U hU m (@current_boundary R h2 n m U hU TG) phi=0 ).
    by rewrite current_boundary_evaluation hFirst hSecond subrr.
- exfalso;apply:hx.2;exists [set y|r<u y];split;last exact:hgt.
  split.
  + exact ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_gt R r)).
  + move=>phi hPhi.
    have hFirst:@current_value R h2 n U hU m BG phi=
      @current_value R h2 n U hU m (@current_boundary R h2 n m U hU T) phi.
      apply:current_measurable_restriction_test_inside=>z hz.
      exact:(hPhi _ hz).
    have hSecond:@current_value R h2 n U hU m.+1 TG (@current_test_exterior_derivative R h2 n m U hU phi)=
      @current_value R h2 n U hU m.+1 T (@current_test_exterior_derivative R h2 n m U hU phi).
      apply:current_measurable_restriction_test_inside=>z hz.
      apply:(hPhi _);exact:(@current_test_exterior_support_subset R h2 n m U hU phi (set_val z) hz).
    rewrite /current_slice_plus -!current_point_evaluation_values !linearB.
    change (@current_value R h2 n U hU m BG phi-
      @current_value R h2 n U hU m (@current_boundary R h2 n m U hU TG) phi=0).
    by rewrite current_boundary_evaluation hFirst hSecond current_boundary_evaluation subrr.

Qed.

(** Source for [current_slice_countable_exceptional_equality]: the joint
    corollary of the two assertions in Federer 4.2.1, p. 395: outside one
    countable set of real levels, both variations vanish on u^{-1}{r} and
    therefore the plus and minus slice are equal. *)
Theorem current_slice_countable_exceptional_equality:
  exists E:set R,countable E /\
    forall r,(~`E) r->current_slice_plus r=current_slice_minus r.
Proof.
have [E [hE hNull]]:=current_slice_countable_exceptional_levels.
exists E;split;first exact:hE.
move=>r hr.
exact:(current_slice_plus_eq_minus_of_null_levels (r:=r)
  (hNull r hr).1 (hNull r hr).2).
Qed.

End CurrentSlices.

Section NormalBoundaryDecomposition.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U.

(** Source for [normal_current_residual_boundary_decomposition]: the normal
    decomposition T=(T-dS)+dS used throughout Federer 4.2.1, p. 396, in the
    genuine same-compact normal-current form supplied by 4.1.12, pp. 367–368.
    Both S and T-dS remain normal and supported in K; degree zero, empty U
    and arbitrary real scalar types retain their existing conventions. *)
Theorem normal_current_residual_boundary_decomposition
    (T:@current_space R h2 n U hU m):
  @normal_currents_supported_in R h2 n U hU m K T->
  exists S:@current_space R h2 n U hU m.+1,
    @normal_currents_supported_in R h2 n U hU m.+1 K S /\
    @normal_currents_supported_in R h2 n U hU m K (T-
      @current_boundary R h2 n m U hU S) /\
    T=(T-@current_boundary R h2 n m U hU S)+
      @current_boundary R h2 n m U hU S.
Proof.
move=>hT.
have [A [S [hA [hS [hDecomposition hCost]]]]]:=
  @normal_current_flat_minimum_pair R h2 n m U hU K T hT.
have hResidual:T-@current_boundary R h2 n m U hU S=A.
  by rewrite hDecomposition addrK.
exists S;split;first exact:hS.
split.
- by rewrite hResidual.
- by rewrite hResidual hDecomposition.
Qed.
End NormalBoundaryDecomposition.

