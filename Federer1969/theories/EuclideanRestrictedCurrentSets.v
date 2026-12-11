(** Federer (1969), 4.1.32, p. 393: the
    literal restricted Euclidean currents respect intersections
    and Lebesgue-null changes of their original sets.
    Reuse the previous actual current restriction laws
    and the exact full-domain Lebesgue variation of E^m.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMeasurableRestriction CurrentMeasurableRestrictionIntersection
  CurrentMeasurableRestrictionWhole CurrentRestrictionAlmostSets CompactCurrentSetRestriction
  EuclideanFundamentalCurrent EuclideanFundamentalCurrentVariation EuclideanFullDomainMeasure
  EuclideanCharacteristicRestriction EuclideanRestrictedCompactSupport
  EuclideanLebesgueDimensions DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP
  MeasureUP MeasurePushforward MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EuclideanRestrictedCurrentSets.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X
  (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation FT:=(current_domain R n Full).
Local Notation E:=(@euclidean_fundamental_current R h2 n).
Local Notation hE:=(@euclidean_fundamental_current_representable R h2 n).
Local Notation mu:=(@NormalisedCurrent.measure R h2 n n Full hFull E hE).
Local Notation Leb:=(@EuclideanLebesgueDimensions.euclidean_lebesgue_measure R n).

(** Source for [euclidean_restricted_current_almost_sets]: original
    Lebesgue-almost-equal restricting sets give the same actual
    restricted Euclidean current, supporting the closed chamber
    normalization of 4.1.32, p. 393. Every set
    measurability witness and infinite ambient mass remains. *)
Theorem euclidean_restricted_current_almost_sets (B C:set X)
    (hB:measure_measurable Leb B) (hC:measure_measurable Leb C):
  measure_almost_everywhere Leb [set x|B x<->C x]->
  @euclidean_fundamental_restricted_current R h2 n B hB=
    @euclidean_fundamental_restricted_current R h2 n C hC.
Proof.
move=>hAgree.
have hLift:measure_almost_everywhere mu [set x:FT|B (set_val x)<->C (set_val x)].
  rewrite (@euclidean_fundamental_current_variation R h2 n hE)
    euclidean_full_domain_measure_image /measure_almost_everywhere /measure_pushforward.
  exact:hAgree.
exact:(@current_measurable_restriction_almost_sets R h2 n n Full hFull E hE
  [set x:FT|B (set_val x)] [set x:FT|C (set_val x)]
  (@euclidean_restriction_set_measurable R h2 n B hB)
  (@euclidean_restriction_set_measurable R h2 n C hC) hLift).
Qed.

(** Source for [euclidean_restricted_current_intersection]: the
    old Euclidean current, first restricted to B and then
    W, is literally E^m restricted to B intersect W,
    supporting 4.1.32, p. 393. The outer current
    representation and both measurable witnesses remain arbitrary. *)
Theorem euclidean_restricted_current_intersection (B W:set X)
    (hB:measure_measurable Leb B) (hW:measure_measurable Leb W)
    (hBW:measure_measurable Leb (B `&` W))
    (hT:@is_integration_representable_current R h2 n n Full hFull
      (@euclidean_fundamental_restricted_current R h2 n B hB))
    (hSmall:measure_measurable
      (@NormalisedCurrent.measure R h2 n n Full hFull
        (@euclidean_fundamental_restricted_current R h2 n B hB) hT)
      [set x:FT|W (set_val x)]):
  @current_measurable_restriction R h2 n n Full hFull
    (@euclidean_fundamental_restricted_current R h2 n B hB) hT
    [set x:FT|W (set_val x)] hSmall=
    @euclidean_fundamental_restricted_current R h2 n (B `&` W) hBW.
Proof.
pose A:set FT:=[set x|B (set_val x)].
pose D:set FT:=[set x|W (set_val x)].
pose hA:=@euclidean_restriction_set_measurable R h2 n B hB.
pose hD:=@euclidean_restriction_set_measurable R h2 n W hW.
pose hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n n Full hFull E hE)).
pose hAD:=@measure_measurable_intersection R FT mu hm A D hA hD.
have hIntersection:=@current_measurable_restriction_intersection R h2 n n Full hFull
  E hE A hA hT D hD hSmall hAD.
pose hTarget:=@euclidean_restriction_set_measurable R h2 n (B `&` W) hBW.
have hRename:=@current_measurable_restriction_set_congruence R h2 n n Full hFull
  E hE (A `&` D) [set x:FT|(B `&` W) (set_val x)] hAD hTarget (erefl _).
exact:eq_trans hIntersection hRename.
Qed.

(** Source for [euclidean_compact_region_current_intersection]:
    the compact-region alias gives exactly the same literal
    Euclidean intersection current, supporting the cube chamber
    step in 4.1.32, p. 393. No current model
    or support neighbourhood is substituted for W. *)
Theorem euclidean_compact_region_current_intersection (B W:set X)
    (hB:measure_measurable Leb B)
    (hCompact:@compact (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) W)
    (hBW:measure_measurable Leb (B `&` W))
    (hT:@is_integration_representable_current R h2 n n Full hFull
      (@euclidean_fundamental_restricted_current R h2 n B hB)):
  @current_compact_set_restriction R h2 n n Full hFull W hCompact
    (@euclidean_fundamental_restricted_current R h2 n B hB) hT=
    @euclidean_fundamental_restricted_current R h2 n (B `&` W) hBW.
Proof.
exact:(@euclidean_restricted_current_intersection B W hB
  (@compact_euclidean_region_measurable R n W hCompact) hBW hT
  (@compact_current_set_variation_measurable R h2 n n Full hFull W hCompact
    (@euclidean_fundamental_restricted_current R h2 n B hB) hT)).
Qed.
End EuclideanRestrictedCurrentSets.
