(** Federer (1969), 4.2.29, pp. 434–435. Positivity on
    open neighborhoods covering U gives positivity in U,
    since the original ambient space has a countable base. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality functions reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  NormDifferentialUP ComplexEuclideanCoordinates ExteriorGrading ExteriorMaps
  HolomorphicCoordinateNorm ComplexNormUP StandardHermitianCoordinates
  ComplexOrientation InnerOwnNormTopology HomeomorphismUP EuclideanLebesgueHaar
  CountableBaseLindelof CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  CurrentSupportGeometry CurrentRadonSupport NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic HolomorphicChainUP
  HolomorphicOpenPositiveTrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicPositiveLocality.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation X := (R_n R (n+n)).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm hB).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hB)).
Local Notation XI := (inner_metric_space hB).
Local Notation CT := (real_norm_metric_space
  (complex_norm_real (@holomorphic_coordinate_norm_laws R n))).
Local Notation pair := (@complex_real_coordinate_hom R n).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Local Notation p := (m+m)%N.
Local Notation Positive x := (@positive_complex_vector R CX p
  (@exterior_power_map R X XR (hom_as_linear unpair) p x)).
Variables W U : set CX.
Local Notation WR := (unpair @^-1` W).
Local Notation UR := (unpair @^-1` U).
Hypothesis hW : forall x, WR x -> norm_domain_interior NX WR x.
Local Notation WT := (current_domain R (n+n) WR).
Local Notation C := (@current_space R h2 (n+n) WR hW p).
Variable T : C.
Variable hT : @is_integration_representable_current R h2 (n+n) p WR hW T.
Local Notation spt := (@current_support R h2 (n+n) WR hW p T).
Local Notation mu := (@NormalisedCurrent.measure R h2 (n+n) p WR hW T hT).
Local Notation eta := (@NormalisedCurrent.auxiliary_density R h2 (n+n) p WR
  hW T hT).
Local Notation P := [set x : WT | Positive (eta x)].
Local Notation HolPos V := (@is_holomorphic_chain_positive R n h2 W hW V m T).
Local Notation pre V := (unpair @^-1` V).

(** Source for [holomorphic_chain_positive_subopen]:
    actual normalized positivity of a holomorphic chain in
    Federer 4.2.29, p. 434 passes to smaller regions. *)
Lemma holomorphic_chain_positive_subopen V : V `<=` U -> HolPos U -> HolPos V.
Proof.
move=> hVU hPos.
apply: (@holomorphic_chain_positive_representative R h2 n m W hW T hT V).2.
have h := (@holomorphic_chain_positive_representative R h2 n m W hW T hT U).1
  hPos.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 (n+n) p WR hW T hT)).
apply: (@measure_null_subset R WT mu hm _ _ _ h).
by move=> x [hx hn]; split=> //; exact: hVU _ hx.
Qed.

(** Source for [holomorphic_chain_positive_of_local]:
    patchwise positivity at the actual support entails
    positivity on U in Federer 4.2.29, p. 434. *)
Theorem holomorphic_chain_positive_of_local :
  (forall x, UR x -> spt x -> exists V : set X,
    @open XT V /\ V x /\
    measure_almost_everywhere_on mu [set y : WT | V (set_val y)] P) -> HolPos U.
Proof.
move=> hLoc.
pose A := UR `&` spt.
pose Good : set (set XI) := [set V : set XI | @open XT V /\
  measure_almost_everywhere_on mu [set y : WT | V (set_val y)] P].
have hOpen V : Good V -> @open XI V.
  move=> [hV _].
  exact: ((@continuousP XI XT (fun x => x)).1
    (homeomorphism_continuous (inner_own_norm_homeomorphism hB)) V hV).
have hCover : A `<=` \bigcup_(V in Good) V.
  move=> x [hxU hxS]; have [V [hV [hxV hPV]]] := hLoc x hxU hxS.
  by exists V; first split.
have [base hBase] := @euclidean_countable_open_base R (n+n).
have [G [hG [hCount hCG]]] := @countable_base_open_subcover XI base A Good
  hBase hOpen hCover.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 (n+n) p WR hW T hT)).
pose Bad V := [set y : WT | V (set_val y)] `\` P.
have hNull : mu (\bigcup_(V in G) Bad V) = 0%E.
  apply: (@measure_null_countable_union R WT [the choiceType of set XI] _ hm
    G Bad hCount).
  by move=> V hV; exact: (hG V hV).2.
pose O := [set y : WT | ~ spt (set_val y)].
have hOut : mu O = 0%E := @current_radon_outside_support_null R h2 (n+n) p WR
  hW T hT.
apply: (@holomorphic_chain_positive_representative R h2 n m W hW T hT U).2.
apply: (@measure_null_subset R WT mu hm _ (O `|` (\bigcup_(V in G) Bad V)) _
  (@measure_null_union R WT mu hm _ _ hOut hNull)).
move=> y [hyU hyBad]; case: (pselect (spt (set_val y)))=> hyS; last by left.
have [V hV hIn] := @hCG (set_val y) (conj hyU hyS).
by right; exists V; last split.
Qed.

(** Source for [holomorphic_chain_positive_of_complex_local]:
    positivity on the complex open patches of the actual
    support is enough for Federer 4.2.29, pp. 434–435. *)
Corollary holomorphic_chain_positive_of_complex_local :
  (forall a, U a -> spt (pair a) -> exists V : set CX,
    @open CT V /\ V a /\ HolPos V) -> HolPos U.
Proof.
move=> hLoc; apply: holomorphic_chain_positive_of_local=> x hxU hxS.
have hS : spt (pair (unpair x)).
  change (spt (complex_real_coordinates (complex_from_real_coordinates x))).
  by rewrite complex_from_real_coordinatesK.
have [V [hV [hxV hPosV]]] := hLoc (unpair x) hxU hS.
exists (pre V); split; first exact: (@holomorphic_chain_real_domain_open R n
  V hV).
split; first exact hxV.
exact: (@holomorphic_chain_positive_representative R h2 n m W hW T hT V).1
  hPosV.
Qed.
End HolomorphicPositiveLocality.
