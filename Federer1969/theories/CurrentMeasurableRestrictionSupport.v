(** Federer (1969), 4.1.32, p. 393: retaining
    the entire actual current support leaves its original
    measurable restriction unchanged. The original Radon
    measure is carried by that support, by 4.1.7,
    so no topological neighbourhood or finite mass premise
    is needed.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct CurrentDomain
  CurrentSpaces CurrentSupportGeometry CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentRadonSupport CurrentMeasurableRestriction CurrentRestrictionAlmostSets
  CurrentMeasurableRestrictionWhole DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureSplit MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_measurable_restriction_support_full]:
    the original restriction to a variation-measurable set
    containing spt T is T, supporting the distinguished
    simplex chamber in 4.1.32, p. 393, by 4.1.7. *)
Theorem current_measurable_restriction_support_full (R:realType)
    (h2:(1+1:R)!=0) n m (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T:@current_space R h2 n U hU m)
    (hT:@is_integration_representable_current R h2 n m U hU T)
    (A:set (current_domain R n U))
    (hA:measure_measurable (@NormalisedCurrent.measure R h2 n m U hU T hT) A):
  (forall x:current_domain R n U,
    @current_support R h2 n U hU m T (set_val x)->A x)->
  @current_measurable_restriction R h2 n m U hU T hT A hA=T.
Proof.
move=>hSupport.
pose UT:=current_domain R n U.
pose mu:=@NormalisedCurrent.measure R h2 n m U hU T hT.
pose hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU T hT)).
have hAgree:measure_almost_everywhere mu [set x:UT|A x<->setT x].
  apply:(@measure_almost_everywhere_mono R UT mu hm _ _ _
    (@current_radon_outside_support_null R h2 n m U hU T hT))=>x hx.
  split;first by move=>_.
  move=>_;exact:hSupport x hx.
have hEqual:=@current_measurable_restriction_almost_sets R h2 n m U hU
  T hT A setT hA (measure_measurable_whole hm) hAgree.
by rewrite hEqual current_measurable_restriction_whole.
Qed.
