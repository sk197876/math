(** Federer (1969), 4.2.26, p. 431. Rectifiable inputs to the
    superlevel truncation of 4.2.2, p. 397, and its open-domain
    Lipschitz pushforward. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  num_normedtype.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates RealMetricBackground RealNormUP NormMetric InnerNorm
  NormDifferentialUP NormOpenDomainLaws HilbertFormCompactness
  SmoothCompactSet SmoothCompactNeighbourhoods
  CurrentDomain CurrentSpaces CurrentMassSealed CurrentMassRepresentation
  CurrentIntegrationCriterion CurrentSupportGeometry
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentMeasurableRestrictionIntersection CurrentMeasurableRestrictionWhole
  CurrentSlicesUP CurrentSliceFlatLength CurrentOpenRestriction
  NormalisedCurrentSealed FlatCurrentsUP IntegralCurrentClassesUP
  RectifiableCurrentBasic RectifiableCurrentApproximationUP
  RectifiableCurrentOpenNeighbourhood
  AdmissibleDeformationUP AdmissibleDeformationImage
  AdmissibleDeformationRectifiableIndex
  AdmissibleDeformationRectifiableRestriction
  MeasureUP MeasureBasic MeasureFiniteClosure
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationRectifiableImageCutoffs.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation CT := (@current_space R h2 n Full hFull m).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation W := (admissible_domain u).
Local Notation hW := (@admissible_domain_interior R n u hu).
Local Notation hWFull := (fun (x : X) (_ : W x) => (Logic.I : Full x)).
Local Notation hc := (@admissible_weight_continuous R n u hu).
Variable T : CT.
Hypothesis hT : @is_integration_representable_current R h2 n m Full hFull T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation U r := (@current_slice_strict_superlevel R n Full u r).
Local Notation hUr r :=
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc m T hT r).
Local Notation res A hA :=
  (@current_measurable_restriction R h2 n m Full hFull T hT A hA).

(** Source for [nu_admissible_rectifiable_cutoff]: the actual
    restriction to {u > r} in Federer 4.2.2, p. 397, for the
    rectifiable currents used in 4.2.26, p. 431. *)
Definition nu_admissible_rectifiable_cutoff r : CT := res (U r) (hUr r).
Local Notation Tr := nu_admissible_rectifiable_cutoff.

(** Source for [nu_admissible_restriction_support_level]:
    the support after truncating at a superlevel lies in the
    corresponding closed superlevel, from Federer 4.1.7, p. 356,
    as used in 4.2.2, p. 397 and 4.2.26, p. 431. *)
Lemma nu_admissible_restriction_support_level (A : set UT)
    (hA : measure_measurable mu A) (s : R) :
  A `<=` U s -> spt (res A hA) `<=` [set x | s <= u x].
Proof.
move=> hAs x hx; rewrite /=; case: (leP s (u x))=> // hlt.
exfalso; apply: hx.2.
exists [set y | u y < s]; split; last exact: hlt.
split.
- exact ((@continuousP XT (real_line_metric R) _).1 hc _ (@open_lt R s)).
move=> phi hPhi.
apply: current_measurable_restriction_test_outside=> z hz hAz.
have hLower : u (set_val z) < s := hPhi _ hz.
by have := lt_trans hLower (hAs z hAz); rewrite ltxx.
Qed.

(** Source for [nu_admissible_rectifiable_restriction_flat_mass]:
    truncation of a rectifiable current has finite mass and is
    flat by Federer 4.1.17, p. 374 and 4.1.24, pp. 380–382.
    This supplies the annular cutoff estimates in 4.2.26, p. 431. *)
Lemma nu_admissible_rectifiable_restriction_flat_mass
    (A : set UT) (hA : measure_measurable mu A) :
  Rect T ->
  @is_flat_current R h2 n m Full hFull (res A hA) /\
  (M (res A hA) < +oo)%E.
Proof.
move=> [K hK].
have hMass := @rectifiable_current_finite_mass R h2 n m Full hFull K T hK.
have hFlat := @rectifiable_current_flat_supported R h2 n m Full hFull K T hK.
split.
- exists K; exact: (@flat_summable_measurable_restriction_supported R h2 n m
    Full hFull K T hT hMass hFlat A hA).
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).
rewrite (@current_measurable_restriction_mass R h2 n m Full hFull T hT A hA).
apply: le_lt_trans (measure_mono hm (subsetT A)) _.
by rewrite -(current_represented_mass_total hT).
Qed.

(** Source for [nu_admissible_rectifiable_cutoff_rectifiable]:
    each superlevel truncation is rectifiable by open
    restriction in Federer 4.1.28–29, pp. 384–386, as used in
    4.2.2, p. 398, for the inputs to 4.2.26, p. 431. *)
Lemma nu_admissible_rectifiable_cutoff_rectifiable r :
  Rect T -> Rect (Tr r).
Proof.
have hOpen : @open XT [set x | r < u x].
  exact: ((@continuousP XT (real_line_metric R) _).1 hc _ (@open_gt R r)).
exact: (@rectifiable_current_open_restriction R h2 n Full hFull m T hT
  [set x | r < u x] hOpen (hUr r)).
Qed.

(** Source for [nu_admissible_rectifiable_cutoff_domain]:
    positive-level cutoffs have support inside {u > 0},
    the domain used in Federer 4.2.2, p. 397, and 4.2.26, p. 431. *)
Lemma nu_admissible_rectifiable_cutoff_domain r :
  0 < r -> spt (Tr r) `<=` W.
Proof.
move=> hr x hx.
have hSub : U r `<=` U r by move=> z hz.
have hh := @nu_admissible_restriction_support_level (U r) (hUr r) r hSub x hx.
change (is_true (0 < u x)).
exact (lt_le_trans hr hh).
Qed.

(** Source for [nu_admissible_rectifiable_cutoff_difference]:
    the difference of two superlevel cutoffs is the original
    annular restriction in Federer 4.2.2, p. 397, also for the
    rectifiable inputs to 4.2.26, p. 431. *)
Lemma nu_admissible_rectifiable_cutoff_difference s r
    (hB : measure_measurable mu (U s `&` ~` U r)) :
  s <= r -> Tr s - Tr r = res (U s `&` ~` U r) hB.
Proof.
move=> hsr.
have hS := @current_measurable_restriction_representable R h2 n m Full hFull
  T hT (U s) (hUr s).
pose a := @NormalisedCurrent.measure R h2 n m Full hFull (Tr s) hS.
have hA1 : measure_measurable a (U r).
  exact: (@current_measurable_restriction_set_measurable R h2 n m Full hFull
    T hT (U s) (hUr s) hS (U r) (hUr r)).
have hCr : measure_measurable mu (~` U r).
  exact: measure_measurable_complement (hUr r).
have hA2 : measure_measurable a (~` U r).
  exact: (@current_measurable_restriction_set_measurable R h2 n m Full hFull
    T hT (U s) (hUr s) hS (~` U r) hCr).
have hPair := @current_measurable_restriction_complement_pair R h2 n m Full
  hFull (Tr s) hS (U r) (~` U r) hA1 hA2
  (fun x => conj (fun h hn => hn h) (@contrapT _)).
have hSet : U s `&` U r = U r.
  apply/seteqP; split=> x; first by case.
  by move=> hx; split=> //; apply: le_lt_trans hsr hx.
have hI1 : measure_measurable mu (U s `&` U r) by rewrite hSet; exact: (hUr r).
have hE1 := @current_measurable_restriction_intersection R h2 n m Full hFull
  T hT (U s) (hUr s) hS (U r) (hUr r) hA1 hI1.
have hE2 := @current_measurable_restriction_intersection R h2 n m Full hFull
  T hT (U s) (hUr s) hS (~` U r) hCr hA2 hB.
have hE3 := @current_measurable_restriction_set_congruence R h2 n m Full hFull
  T hT _ _ hI1 (hUr r) hSet.
rewrite {1}hPair hE1 hE2 hE3.
by rewrite addrC addKr.
Qed.

(** Source for [nu_admissible_rectifiable_open_trace]:
    a compactly supported rectifiable current carried by {u > 0}
    is still rectifiable on that original open target domain.
    This supplies the two cutoff images in Federer 4.2.26, p. 431,
    using the neighbourhood restriction in 4.2.2, pp. 397–398. *)
Lemma nu_admissible_rectifiable_open_trace (P : CT) :
  Rect P -> spt P `<=` W ->
  @is_rectifiable_current R h2 n W hW m
    (@current_open_restriction R h2 n m W Full hW hFull hWFull P).
Proof.
move=> hP hS.
have hCompact := rectifiable_current_compact_support hP.
pose J := @Build_smooth_compact_set R X NX hNX W (spt P) hS hCompact.
have [E hE] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) W hW J.
pose L := @Build_smooth_compact_set R X NX hNX Full
  (smooth_compact_carrier E) (fun _ _ => Logic.I) (smooth_compact_is_compact E).
have hL := @rectifiable_current_interior_index R h2 n Full hFull m L P hP hE.
have hLW : smooth_compact_carrier L `<=` W := smooth_compact_in_domain E.
have hPW := @rectifiable_current_open_neighbourhood R h2 n m Full W
  hFull hW hWFull L hLW P hL.
by eexists; exact hPW.
Qed.
End NuDeformationRectifiableImageCutoffs.
