(** Federer (1969), 4.1.31, p. 390:
    the original normalized auxiliary density
    on an open patch agrees almost
    everywhere with the old density at
    the unchanged source point. This is
    an intermediate representation law, not yet
    the all-point original-orientation postscript. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  CurrentCoefficientNorms CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  CurrentOpenRestriction CurrentOpenRestrictionVariation
  CurrentLocalOpenTraceRepresentation NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  BoundedCurrentDensityUniqueness MeasureUP MeasureAlmostUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LocalTraceDensity.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation VN := (@current_vector_mass R h2 n m).
Variables W U : set X.
Hypothesis hW : forall x,W x->norm_domain_interior NX W x.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Hypothesis hWU : W `<=` U.
Local Notation WT := (current_domain R n W).
Local Notation UT := (current_domain R n U).
Local Notation inc := (@current_open_domain_inclusion R n W U hWU).
Variable T : @current_space R h2 n U hU m.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation S := (@current_open_restriction R h2 n m W U hW hU hWU T).
Hypothesis hSmall : @is_integration_representable_current R h2 n m W hW S.
Local Notation nu := (@NormalisedCurrent.measure R h2 n m W hW S hSmall).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Local Notation xiW := (@NormalisedCurrent.auxiliary_density R h2 n m W hW S hSmall).

(** Source for [current_local_open_density_almost_equal]:
    canonical normalized densities agree on
    the original local open point type,
    by bounded-density uniqueness in 4.1.7,
    pp. 357--358. Unlike a neighbourhood
    replacement, this law requires no containment
    of the whole current support. *)
Theorem current_local_open_density_almost_equal :
  measure_almost_everywhere nu [set x : WT|xi (inc x)=xiW x].
Proof.
have hRep := @current_local_open_trace_representation R h2 n m
  W U hW hU hWU T hT.
have hTrace := @current_local_open_restriction_variation R h2 n m
  W U hW hU hWU T hT hSmall.
have hOriginal := @NormalisedCurrent.laws R h2 n m U hU T hT.
have hNormalW := @NormalisedCurrent.laws R h2 n m W hW S hSmall.
have hBaseW := normalised_distribution_representation_laws hNormalW.
rewrite hTrace in hBaseW.
have hUnit x : VN (xi (inc x))<=1 :=
  normalised_distribution_density_unit_bound hOriginal (inc x).
have hEqual := @bounded_current_density_almost_unique R h2 n m W hW _
  (distribution_representation_measure hRep) (distribution_representation_radon hRep)
  (fun x : WT=>xi (inc x)) xiW
  (distribution_representation_weak_measurable hRep)
  (distribution_representation_weak_measurable hBaseW) hUnit
  (normalised_distribution_density_unit_bound hNormalW)
  (@current_value R h2 n W hW m S)
  (distribution_representation_action hRep) (distribution_representation_action hBaseW).
rewrite hTrace; exact hEqual.
Qed.
End LocalTraceDensity.
