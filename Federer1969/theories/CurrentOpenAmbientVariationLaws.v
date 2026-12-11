(** Federer (1969), 4.1.28(5), p. 385:
    the ambient measure is exactly the original
    current variation. Its total mass, zero mass
    outside U and original support carrier follow
    from the public laws of 4.1.7,
    pp. 357–358. No private representation data
    or construction of the opaque measure is used. *)
From mathcomp Require Import functions boolp all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CurrentMassSealed CurrentMassRepresentation CurrentRadonSupport
  MeasureUP MeasureBasic MeasurePushforward CurrentOpenAmbientVariationUP
  CurrentOpenAmbientVariationSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section AmbientVariationLaws.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation UT := (current_domain R n U).
Variable T : @current_space R h2 n U hU m.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation gamma := (@CurrentOpenAmbientVariation.value R h2 n m U hU T hT).
Local Notation hGamma := (@CurrentOpenAmbientVariation.laws R h2 n m U hU T hT).
Let hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU T hT)).

(** Source for [current_open_ambient_variation_actual]:
    the original ambient variation is the actual
    image of its U variation, supporting
    4.1.28(5), p. 385. This is proved
    from the independent public set laws. *)
Theorem current_open_ambient_variation_actual :
  gamma = measure_pushforward (@set_val XT U) mu.
Proof. apply: funext => A; exact: hGamma A. Qed.

(** Source for [current_open_ambient_variation_measure]:
    ||T|| is an actual measure on the
    ambient space in 4.1.28(5), p. 385. *)
Theorem current_open_ambient_variation_measure : is_measure gamma.
Proof.
rewrite current_open_ambient_variation_actual.
exact: measure_pushforward_is_measure hm.
Qed.

(** Source for [current_open_ambient_variation_total]:
    ||T||(U)=M(T), the original mass identity
    of 4.1.7, p. 358, in the
    ambient notation of 4.1.28(5), p. 385.
    Infinite total variation is permitted here. *)
Theorem current_open_ambient_variation_total :
  gamma setT = @CurrentMass.value R h2 n m U hU T.
Proof.
rewrite (hGamma setT) (@current_represented_mass_total R h2 n m U hU T hT).
congr (mu _); apply/seteqP; by split=> x _.
Qed.

(** Source for [current_open_ambient_variation_domain_total]:
    the literal original identity ||T||(U)=M(T),
    Federer 4.1.7, p. 358, in the
    ambient notation of 4.1.28(5), p. 385. *)
Theorem current_open_ambient_variation_domain_total :
  gamma U = @CurrentMass.value R h2 n m U hU T.
Proof.
rewrite (hGamma U) (@current_represented_mass_total R h2 n m U hU T hT).
congr (mu _); apply/seteqP; split=> x _; first exact: Logic.I.
exact: set_valP x.
Qed.

(** Source for [current_open_ambient_variation_outside_domain]:
    viewing the original variation on the ambient
    space gives zero mass outside U, as
    used in 4.1.28(5), p. 385. *)
Theorem current_open_ambient_variation_outside_domain : gamma (~` U) = 0%E.
Proof.
rewrite (hGamma (~` U)).
have hEmpty : (set_val @^-1` (~` U) : set UT) = set0.
  apply/seteqP; split=> [x hx|x []].
  exact: hx (set_valP x).
by rewrite hEmpty (measure_empty hm).
Qed.

(** Source for [current_open_ambient_variation_carried]:
    the original support carries the actual
    variation, by 4.1.7, pp. 357–358,
    supporting B contained in spt T and
    the last measure identity of 4.1.28,
    p. 385. No larger compact is substituted. *)
Theorem current_open_ambient_variation_carried :
  gamma (~` (@current_support R h2 n U hU m T)) = 0%E.
Proof.
rewrite (hGamma (~` (@current_support R h2 n U hU m T))).
exact: (@current_radon_outside_support_null R h2 n m U hU T hT).
Qed.
End AmbientVariationLaws.
