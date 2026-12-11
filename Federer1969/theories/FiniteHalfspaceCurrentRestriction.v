(** Federer (1969), 4.1.32, p. 393: the
    literal original restriction to a finite family
    of closed affine sides. This is an abbreviation
    of the existing measurable restriction, with relative
    Borel measurability proved from the original closed
    loci. It selects no current or geometric witness.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import IsotropyGroupTopology
  Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMeasurableRestriction PolyhedralFiniteHalfspaces
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP TopologicalBorel RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FiniteHalfspaceCurrentRestriction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m q:nat.
Variable U:set (R_n R n).
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Variable a:'I_q->Hom (R_n R n) R^o.
Variable c:'I_q->R.
Variable T:@current_space R h2 n U hU m.
Variable hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation UT:=(current_domain R n U).
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation A:=[set x:UT|@polyhedral_finite_halfspaces R n q a c (set_val x)].

(** Source for [finite_halfspace_current_restriction_measurable]:
    the original finite closed-side conjunction is measurable
    for ||T||, supporting the common cell cuts of
    4.1.32, p. 393. The original open U and
    arbitrary representation witness are unchanged. *)
Theorem finite_halfspace_current_restriction_measurable:measure_measurable mu A.
Proof.
pose hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
pose hm:=distribution_representation_measure hBase.
pose hr:=distribution_representation_radon hBase.
have hClosed:@closed UT A.
  apply:preimage_closed;last exact:polyhedral_finite_halfspaces_closed.
  move=>x hx;exact:(@set_type_val_continuous
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) U x).
exact:(@borel_regular_borel_measurable R UT mu hm
  (radon_borel_regular hm hr) A (closed_borel_set hClosed)).
Qed.

(** Source for [finite_halfspace_current_restriction]: T
    restricted to all original finite affine inequalities,
    supporting 4.1.32, p. 393. The empty family
    is the whole original domain. *)
Definition finite_halfspace_current_restriction:@current_space R h2 n U hU m:=
  @current_measurable_restriction R h2 n m U hU T hT A
    finite_halfspace_current_restriction_measurable.

(** Source for [finite_halfspace_current_restriction_representable]:
    the actual original finite restriction remains represented,
    supporting the successive cuts of 4.1.32, p. 393,
    by the public restriction law of 4.1.7. *)
Theorem finite_halfspace_current_restriction_representable:
  @is_integration_representable_current R h2 n m U hU
    finite_halfspace_current_restriction.
Proof. exact:current_measurable_restriction_representable. Qed.
End FiniteHalfspaceCurrentRestriction.
