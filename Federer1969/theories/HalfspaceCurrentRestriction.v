(** Federer (1969), 4.1.32, p. 393: the
    original closed affine halfspace is measurable for
    every represented current. Its restriction is
    the already defined measurable restriction from
    4.1.7, p. 356, with the actual relative
    Borel measurability proved internally. The alias
    introduces no new choice witness.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import IsotropyGroupTopology
  Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  PolyhedralHalfspaceGeometry CurrentMeasurableRestriction MeasureUP
  TopologicalBorel BorelRegularMeasureUP RadonMeasureUP RadonBorelRegularity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HalfspaceCurrentRestriction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R n U).
Variable a:Hom X R^o.
Variable c:R.
Variable T:@current_space R h2 n U hU m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation A:=[set x:UT|a (set_val x)<=c].

(** Source for [halfspace_current_restriction_measurable]:
    the original restricting set is measurable for
    the actual variation of T, supporting the
    fourth proposition of 4.1.32, p. 393.
    Closedness is relative to the given U. *)
Theorem halfspace_current_restriction_measurable:measure_measurable mu A.
Proof.
pose hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
pose hm:=distribution_representation_measure hBase.
pose hr:=distribution_representation_radon hBase.
have hClosed:@closed UT A.
  exact (@preimage_closed UT (real_norm_metric_space hNX)
    (fun x : UT=>set_val x) (@polyhedral_closed_halfspace R n a c)
    (fun x _=>@set_type_val_continuous (real_norm_metric_space hNX) U x)
    (@polyhedral_halfspace_closed R n a c)).
exact:(@borel_regular_borel_measurable R UT mu hm
  (radon_borel_regular hm hr) A (closed_borel_set hClosed)).
Qed.

(** Source for [halfspace_current_restriction]: T
    restricted to the literal original A={a<=c},
    Federer 4.1.32, p. 393. This abbreviation
    applies the previous measurable restriction; the
    current remains on the original U. *)
Definition halfspace_current_restriction:@current_space R h2 n U hU m:=
  @current_measurable_restriction R h2 n m U hU T hT A
    halfspace_current_restriction_measurable.

(** Source for [halfspace_current_restriction_representable]:
    the original halfspace restriction remains represented,
    supporting the following cut-point cone identities
    in 4.1.32, p. 393. *)
Theorem halfspace_current_restriction_representable:
  @is_integration_representable_current R h2 n m U hU halfspace_current_restriction.
Proof. exact:current_measurable_restriction_representable. Qed.
End HalfspaceCurrentRestriction.
