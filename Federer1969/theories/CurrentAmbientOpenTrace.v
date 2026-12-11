(** Federer (1969), 4.2.29, p. 435. The exact variation of
    the current on an open patch is the original ambient
    measure restricted to that patch. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion CurrentOpenRestriction
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentLocalOpenTraceRepresentation CurrentOpenRestrictionVariation
  OpenSubtypeTraceMeasure NormalisedCurrentSealed MeasureRestriction
  MeasurePushforward.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [current_ambient_open_restriction_trace]: the
    original measure restriction on the left of the local
    equality in Federer 4.2.29, p. 435, in ambient coordinates. *)
Theorem current_ambient_open_restriction_trace (R : realType)
    (h2 : (1+1:R) != 0) n m (W V : set (R_n R n))
    (hW : forall x, W x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) W x)
    (hV : forall x, V x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) V x)
    (hVW : V `<=` W)
    (T : @current_space R h2 n W hW m)
    (hT : @is_integration_representable_current R h2 n m W hW T) :
  let S := @current_open_restriction R h2 n m V W hV hW hVW T in
  forall hS : @is_integration_representable_current R h2 n m V hV S,
  @CurrentOpenAmbientVariation.value R h2 n m V hV S hS =
  measure_restrict (@CurrentOpenAmbientVariation.value R h2 n m W hW T hT) V.
Proof.
move=> S hS.
pose X := R_n R n.
pose XT := real_norm_metric_space (inner_norm_real_norm
  (@euclidean_inner_productP R n)).
pose WT := current_domain R n W.
pose VT := current_domain R n V.
pose inc := @current_open_domain_inclusion R n V W hVW.
rewrite (@current_open_ambient_variation_actual R h2 n m V hV S hS)
  (@current_open_ambient_variation_actual R h2 n m W hW T hT)
  (@current_local_open_restriction_variation R h2 n m V W hV hW hVW T hT hS).
apply: funext=> E.
rewrite /measure_pushforward /measure_restrict /open_subtype_trace_measure.
congr (@NormalisedCurrent.measure R h2 n m W hW T hT _).
apply/seteqP; split.
- move=> x [y hY <-].
  have e := @current_open_domain_inclusion_value R n V W hVW y.
  by change ((V `&` E) (set_val (inc y))); rewrite e; exact: conj (set_valP
  y) hY.
move=> x [hxV hxE].
pose y : VT := exist _ (set_val x) (mem_set hxV).
exists y; first exact hxE.
apply: val_inj.
exact: (@current_open_domain_inclusion_value R n V W hVW y).
Qed.
