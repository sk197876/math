(** Federer (1969), 4.1.32, p. 393: actual
    restrictions to compact common regions use the old
    measurable current restriction. Compactness proves the
    required relative Borel measurability; no region model,
    normalization or current witness is chosen here.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import IsotropyGroupTopology
  RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMeasurableRestriction DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP TopologicalBorel
  MeasureUP RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactCurrentSetRestriction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Variable W:set X.
Hypothesis hW:@compact (real_norm_metric_space hNX) W.
Variable T:@current_space R h2 n U hU m.
Variable hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation UT:=(current_domain R n U).
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).

(** Source for [compact_current_set_variation_measurable]: every
    original compact region is measurable for the actual
    relative current variation, supporting 4.1.32, p. 393. *)
Theorem compact_current_set_variation_measurable:
  measure_measurable mu [set x:UT|W (set_val x)].
Proof.
pose hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
pose hm:=distribution_representation_measure hBase.
pose hr:=distribution_representation_radon hBase.
have hClosed:@closed UT [set x:UT|W (set_val x)].
  apply:preimage_closed;last exact:compact_closed (@metric_hausdorff R _) hW.
  move=>x hx;exact:(@set_type_val_continuous (real_norm_metric_space hNX) U x).
exact:(@borel_regular_borel_measurable R UT mu hm (radon_borel_regular hm hr)
  [set x:UT|W (set_val x)] (closed_borel_set hClosed)).
Qed.

(** Source for [current_compact_set_restriction]: the actual
    original T restricted to W, supporting the finite
    common-cell cuts of 4.1.32, p. 393. This is
    only an abbreviation of the original restriction. *)
Definition current_compact_set_restriction:@current_space R h2 n U hU m:=
  @current_measurable_restriction R h2 n m U hU T hT
    [set x:UT|W (set_val x)] compact_current_set_variation_measurable.
End CompactCurrentSetRestriction.
