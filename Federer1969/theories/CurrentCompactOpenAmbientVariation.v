(** Federer (1969), 4.1.28(5), p. 385:
    the original variation of a compactly supported
    current on an arbitrary open U is
    Radon on the ambient Euclidean space.
    Reuse the support-carried proper-image theorem
    from 4.1.7, p. 359; global properness
    of the open inclusion is unnecessary. *)
From mathcomp Require Import functions all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import FiniteCoordinates
  RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearMaps CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CurrentRadonSupport IsotropyGroupTopology FiniteNormEquivalence
  ProperMapUP CompactPushforwardSupport RadonMeasureUP RadonCarriedProperPushforward
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_compact_open_ambient_variation_radon]:
    actual Radon variation in the arbitrary-open
    version of Federer 4.1.28(5), p. 385.
    The original current support is retained,
    including empty U and empty support.
    No global finite-mass or proper-inclusion
    premise is inserted. *)
Theorem current_compact_open_ambient_variation_radon (R : realType)
    (h2 : (1+1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU m)
    (hT : @is_integration_representable_current R h2 n m U hU T) :
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (@current_support R h2 n U hU m T) ->
  is_radon_measure (@CurrentOpenAmbientVariation.value R h2 n m U hU T hT).
Proof.
move=> hCompact.
pose X := R_n R n.
pose N := inner_norm (@euclidean_inner_productP R n).
pose hN := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hN.
pose UT := current_domain R n U.
pose mu := @NormalisedCurrent.measure R h2 n m U hU T hT.
pose hRep := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
pose hm := distribution_representation_measure hRep.
pose hr := distribution_representation_radon hRep.
pose K : set XT := @current_support R h2 n U hU m T.
have hKU : K `<=` U by move=> x hx; exact: hx.1.
pose S : set UT := set_val @^-1` K.
have hS : @compact UT S := @set_type_compact_preimage XT U K hCompact hKU.
have hCarried : mu (~` S) = 0%E.
  exact: (@current_radon_outside_support_null R h2 n m U hU T hT).
pose ST := [the topologicalType of set_type S].
have hPre := @set_type_compact_preimage UT S S hS (fun _ hx => hx).
have hWhole : @compact ST setT.
  have hSet : (set_val @^-1` S : set ST) = setT.
    apply/seteqP; split=> x _; first exact: Logic.I.
    exact: set_valP x.
  by rewrite -hSet.
have hEmbedding := @set_type_val_continuous XT U.
pose F := fun x : ST => (set_val (set_val x) : XT).
have hF : continuous F.
  move=> x; exact: (@continuous_comp ST UT XT set_val set_val x
    (@set_type_val_continuous UT S x) (hEmbedding (set_val x))).
have hProper := @compact_source_continuous_map_proper ST XT F hWhole
  (@metric_hausdorff R XT) hF.
rewrite (@current_open_ambient_variation_actual R h2 n m U hU T hT).
exact: (@carried_proper_radon_pushforward R UT XT mu hm hr S hCarried
  set_val hEmbedding (@metric_hausdorff R XT)
  (@finite_norm_locally_compact R X n (@coordinate_basis R n)
    (@coordinate_basisP R n) N hN) hProper).
Qed.
