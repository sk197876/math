(** Federer (1969), 4.1.7, p. 356: restriction
    to the whole original domain leaves the actual
    represented current unchanged. These exact set and
    witness adapters support finite common cuts in
    4.1.32, p. 393. No current construction or
    mass hypothesis is added.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentDomain CurrentSpaces
  CurrentEvaluation CurrentIntegrationCriterion CurrentMultivectorDual MultivectorDualSealed
  NormalisedCurrentSealed CurrentMeasurableRestriction
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CharacteristicFunctionUP CharacteristicFunctionSealed RealSubsetCharacteristicIntegral
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentMeasurableRestrictionWhole.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Variable U:set (R_n R n).
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation UT:=(current_domain R n U).
Variable T:@current_space R h2 n U hU m.
Variable hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).

(** Source for [current_measurable_restriction_set_congruence]:
    the original restriction depends on the actual set,
    not its measurability witness, supporting the finite
    geometric cuts of 4.1.32, p. 393, from 4.1.7. *)
Lemma current_measurable_restriction_set_congruence (A B:set UT)
    (hA:measure_measurable mu A) (hB:measure_measurable mu B):
  A=B->@current_measurable_restriction R h2 n m U hU T hT A hA=
    @current_measurable_restriction R h2 n m U hU T hT B hB.
Proof.
move=>hSet;subst B.
have hProof:hA=hB:=Prop_irrelevance _ _.
by rewrite hProof.
Qed.

(** Source for [current_measurable_restriction_whole]: T
    restricted to U is T, directly from the original
    characteristic test action of 4.1.7, p. 356,
    for the empty-cut base in 4.1.32, p. 393.
    Every representation and whole-set measurable witness
    is retained, even for empty U. *)
Theorem current_measurable_restriction_whole
    (hWhole:measure_measurable mu setT):
  @current_measurable_restriction R h2 n m U hU T hT setT hWhole=T.
Proof.
apply:(@current_values_extensional R h2 n m U hU)=>phi.
pose eta:=@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT.
pose F x:=pairing (eta x)
  (@current_test_value R h2 n U hU m phi (set_val x)).
have hOne:is_characteristic_function (setT:set UT) (fun _=>(1:R)).
  constructor;first by move=>x _.
  by move=>x hOutside;exfalso;apply:hOutside.
have hSubset:=@current_measurable_restriction_action R h2 n m U hU
  T hT setT hWhole phi.
have hIntegral:=(@real_subset_characteristic_integral R UT mu setT
  (fun _=>(1:R)) F _ hOne).1 hSubset.
have hPoint:(fun x:UT=>(1:R)*F x)=F.
  by apply:funext=>x;rewrite mul1r.
rewrite hPoint in hIntegral.
have hOriginal:=distribution_representation_action
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU T hT)) phi.
change (is_measure_integral mu (real_total_integrand
  (fun x:UT=>@MultivectorDual.evaluation R (R_n R n) m (eta x)
    (@current_test_value R h2 n U hU m phi (set_val x))))
  (@current_value R h2 n U hU m T phi)%:E) in hOriginal.
have hEvaluated : (fun x:UT=>@MultivectorDual.evaluation R (R_n R n) m (eta x)
    (@current_test_value R h2 n U hU m phi (set_val x))) = F.
  apply: funext=>x; exact (@MultivectorDual.laws R (R_n R n) m
    (eta x) (@current_test_value R h2 n U hU m phi (set_val x))).
rewrite hEvaluated in hOriginal.
exact:EFin_inj (measure_integral_unique hIntegral hOriginal).
Qed.
End CurrentMeasurableRestrictionWhole.
