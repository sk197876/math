(** Federer (1969), 4.3.16, pp. 455–456. Restriction of the
    residual and filling to the test region confines both
    supports to its closure without increasing the masses. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentIntegrationCriterion CurrentMassSealed CurrentMassRepresentation
  CurrentFiniteMassRepresentation CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation AnalyticChainCutLocalSupport
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP RadonMeasureUP MeasureUP MeasureBasic
  MetricSubsetBackground IsotropyGroupTopology IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  AdmissibleDeformationRectifiableIndex LocalFlatCurrentNeighbourhood.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalFlatCurrentCompactWitness.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation M d := (@CurrentMass.value R h2 n d U hU).
Local Notation Spt d := (@current_support R h2 n U hU d).
Local Notation Rect d := (@is_rectifiable_current R h2 n U hU d).
Local Notation bd := (@current_boundary R h2 n m U hU).
Variable W : set XT.
Hypothesis hW : open W.

(** Source for [local_flat_rectifiable_open_cut]: the restriction
    used in 4.3.16, pp. 455–456. The open restriction of a
    rectifiable current is rectifiable by 4.1.28, pp. 384–385. *)
Local Lemma local_flat_rectifiable_open_cut d (T : C d) :
  Rect d T -> exists S : C d,
    Rect d S /\ (M d S <= M d T)%E /\
    Spt d S `<=` closure W /\ Spt d (T-S) `<=` ~` W.
Proof.
move=> hTR.
have hT := current_finite_mass_representation (rectifiable_current_is_flat_finite_mass hTR).2.
pose mu := @NormalisedCurrent.measure R h2 n d U hU T hT.
have hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n d U hU T hT).
have hm := distribution_representation_measure hBase.
have hRadon := distribution_representation_radon hBase.
pose A : set UT := set_val @^-1` W.
have hA : measure_measurable mu A.
  apply: (@radon_open_measurable R UT mu hRadon).
  exact: ((@continuousP UT XT set_val).1 (@set_type_val_continuous XT U) W hW).
pose S := @current_measurable_restriction R h2 n d U hU T hT A hA.
exists S; split.
  exact: (@rectifiable_current_open_restriction R h2 n U hU d T hT W hW hA hTR).
split.
  rewrite (@current_measurable_restriction_mass R h2 n d U hU T hT A hA).
  rewrite (current_represented_mass_total hT).
  exact (@measure_mono R UT mu hm A setT (subsetT A)).
split.
- have hClosed : closed (closure W) := @closed_closure XT W.
  have hAway z : A z -> (~` closure W) (set_val z) -> ~ Spt d T (set_val z).
    by move=> hz hz' _; exact: hz' (@subset_closure XT W (set_val z) hz).
  have h := @analytic_chain_cut_local_support R h2 n d U hU T hT A hA
    (~` closure W) (closed_openC hClosed) hAway.
  by move=> x hx; apply: contrapT=> hX; exact: (h x hx).2 hX.
- have h := @analytic_chain_cut_interior_agreement R h2 n d U hU T hT A hA W hW
    (fun z hz => hz).
  by move=> x hx; exact: (h x hx).2.
Qed.

(** Source for [federer_4_3_16_compact_witness]: the optional
    support condition in Federer 4.3.16, p. 456. *)
Theorem federer_4_3_16_compact_witness delta (T : C m) :
  @local_flat_current_near R h2 n m U hU W delta T <->
  exists (A : C m) (B : C m.+1),
    Rect m A /\ Rect m.+1 B /\ (M m A + M m.+1 B < delta%:E)%E /\
    Spt m (T - A - bd B) `<=` ~` W /\
    Spt m A `|` Spt m.+1 B `<=` closure W.
Proof.
split; last by move=> [A [B [hA [hB [hM [hOff _]]]]]]; exists A, B; repeat split.
move=> [D [E [hD [hE [hM hOff]]]]].
have [A [hA [hAD [hAS hDA]]]] := local_flat_rectifiable_open_cut hD.
have [B [hB [hBE [hBS hEB]]]] := local_flat_rectifiable_open_cut hE.
exists A, B; split=> //; split=> //; split.
  exact: le_lt_trans (leeD hAD hBE) hM.
split; last by move=> x [hx|hx]; [exact: hAS x hx|exact: hBS x hx].
have -> : T - A - bd B =
    (T - D - bd E) + ((D-A)+bd (E-B)).
  rewrite linearB !addrA [(T-D-bd E)+D]addrAC subrK.
  by rewrite (addrAC T (- bd E) (- A)) subrK.
have hA' := @current_support_linear_union R h2 n m U hU 1 (D-A) (bd (E-B)).
have hB' := @current_support_linear_union R h2 n m U hU 1
  (T-D-bd E) ((D-A)+bd (E-B)).
rewrite scale1r in hA'.
rewrite scale1r in hB'.
move=> x hx; case: (hB' x hx); first exact: hOff x.
move=> hPair; case: (hA' x hPair); first exact: hDA x.
by move=> hBd; exact: hEB x (current_boundary_support_subset hBd).
Qed.
End LocalFlatCurrentCompactWitness.
