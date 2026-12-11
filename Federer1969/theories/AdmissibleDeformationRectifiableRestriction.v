(** Federer (1969), 4.2.2, p. 398, supporting "If T is rectifiable, so
    are f_{#u}T and H_u(f,g)T": the restriction T restricted to O of a
    rectifiable current T of positive dimension m to an open set O is
    rectifiable.  Federer uses this tacitly; it follows from condition
    4.1.28(5), p. 385.  The variation of T restricted to O is ||T||
    restricted to O (4.1.7, p. 356), its orienting field agrees
    ||T|| almost everywhere on O with that of T (4.1.7, p. 357), and the
    densities and approximate tangent cones of ||T|| restricted to O
    agree with those of ||T|| at the points of O. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms CurrentCoefficientNorms
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion CurrentMultivectorDual
  CurrentSlicesUP
  NormalisedCurrentSealed OpenCurrentDensityUP CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentRepresentedDensityVariation
  CurrentRepresentedUnitDensity CurrentMassSealed CurrentMassRepresentation
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP SmoothCompactSet CurrentSupportGeometry
  CurrentOrientationSealed CurrentOrientationAlmost
  CurrentOpenAmbientVariationUP CurrentOpenAmbientVariationSealed
  RectifiableSetUP IntegralCurrentClassesUP RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableCurrentCharacterisationUP
  RectifiableCurrentCharacterisation AdmissibleDeformationRectifiableLocal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [measure_restrict_almost_everywhere]: a property holding
    mu almost everywhere holds (mu restricted to A) almost everywhere,
    Federer 2.1.2, p. 54; supporting Federer 4.2.2, p. 398. *)
Lemma measure_restrict_almost_everywhere (R : realType) (I : choiceType)
    (mu : set I -> \bar R) (hm : is_measure mu) (A P : set I) :
  measure_almost_everywhere mu P ->
  measure_almost_everywhere (measure_restrict mu A) P.
Proof.
rewrite /measure_almost_everywhere /measure_restrict=> hP.
apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
by rewrite -hP; apply: measure_mono hm _ _ (@subIsetr _ A (~` P)).
Qed.

(** Source for [measure_restrict_almost_everywhere_set]: mu restricted
    to A is concentrated on A, Federer 2.1.2, p. 54; supporting
    Federer 4.2.2, p. 398. *)
Lemma measure_restrict_almost_everywhere_set (R : realType) (I : choiceType)
    (mu : set I -> \bar R) (hm : is_measure mu) (A : set I) :
  measure_almost_everywhere (measure_restrict mu A) A.
Proof.
by rewrite /measure_almost_everywhere /measure_restrict setICr
  (measure_empty hm).
Qed.

Section AdmissibleDeformationRectifiableRestriction.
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
Local Notation C := (@current_space R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation spt := (@current_support R h2 n U hU m).
Local Notation Rect := (@is_rectifiable_current R h2 n U hU m).
Local Notation DN := (@current_vector_mass R h2 n m).
Hypothesis hPositive : (0 < m)%N.
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation k := (@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Variable O : set X.
Hypothesis hO : @open XT O.
Local Notation A := [set z : UT | O (set_val z)].
Hypothesis hA : measure_measurable mu A.
Local Notation S := (@current_measurable_restriction R h2 n m U hU T hT A hA).

(** Source for [rectifiable_current_compact_support]: a rectifiable
    current has compact support, Federer 4.1.24, p. 381; supporting
    Federer 4.2.2, p. 398. *)
Lemma rectifiable_current_compact_support (P : C) :
  Rect P -> @compact XT (spt P).
Proof.
move=> [K hK].
exact: current_support_compact_bound (rectifiable_current_support hK).
Qed.

(** Source for [rectifiable_current_open_restriction_orientation]: the
    restriction S of T to the open set O has the normalized density of T
    at ||S|| almost all points, by the representation of S with the
    density chi_O k with respect to ||T|| and the uniqueness in 4.1.7,
    pp. 357-358; supporting Federer 4.2.2, p. 398. *)
Lemma rectifiable_current_open_restriction_orientation
    (hS : @is_integration_representable_current R h2 n m U hU S) :
  measure_almost_everywhere (measure_restrict mu A)
    [set x | DN (k x) = 1 ->  A x ->
      @NormalisedCurrent.auxiliary_density R h2 n m U hU S hS x = k x].
Proof.
pose hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
have hm := distribution_representation_measure hBase.
have hr := distribution_representation_radon hBase.
have hRep := @current_measurable_restriction_density_representation R h2 n m
  U hU T hT A hA.
have hField : @is_locally_integrable_open_current_density R h2 n m U mu
    (fun x => @CharacteristicFunction.value R UT A x *: k x).
  exact: conj (distribution_representation_weak_measurable hRep)
    (distribution_representation_compact_norm hRep).
have [w [_ [_ [_ [hRecon hAgree]]]]] := @current_represented_unit_density
  R h2 n m U hU mu hm hr _ hField S hRep hS.
rewrite -(current_represented_original_variation hm hr hField hRep hS) in
  hAgree.
rewrite (current_measurable_restriction_variation hS) in hAgree.
apply: (measure_almost_everywhere_mono
  (measure_restrict_is_measure hm A) _ hAgree)=> x hwx hk hx.
rewrite -hwx; have := hRecon x.
rewrite (characteristic_on_set (@CharacteristicFunction.laws R UT A) hx).
by rewrite !scale1r hk scale1r.
Qed.

(** Source for [rectifiable_current_positive_open_restriction]: T
    restricted to an open set O is rectifiable whenever T is rectifiable
    of positive dimension, by condition (5) of 4.1.28, p. 385; this is
    used without comment for "If T is rectifiable, so are f_{#u}T and
    H_u(f,g)T", Federer 4.2.2, p. 398. *)
Theorem rectifiable_current_positive_open_restriction : Rect T -> Rect S.
Proof.
move=> hRect.
have hCompact := rectifiable_current_compact_support hRect.
have hSupportS : spt S `<=` spt T.
  exact: current_measurable_restriction_support_subset.
have hCompactS : @compact XT (spt S).
  have [K hK] := hRect.
  apply: (current_support_compact_bound (K := K)).
  exact: subset_trans hSupportS (rectifiable_current_support hK).
have h5 := ((@federer_4_1_28 R h2 n m U hU T hCompact hPositive).2.2.2).1
  hRect.
apply: ((@federer_4_1_28 R h2 n m U hU S hCompactS hPositive).2.2.2).2.
case: h5=> hMT [hT0 h5].
rewrite (Prop_irrelevance hT0 hT) /= in h5.
case: h5=> [[hCount hFinite] hAE].
have hmG := hCount.1.
pose hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
have hm := distribution_representation_measure hBase.
pose hS := @current_measurable_restriction_representable R h2 n m U hU T hT
  A hA.
pose gamma := @CurrentOpenAmbientVariation.value R h2 n m U hU T hT.
have hGamma : @CurrentOpenAmbientVariation.value R h2 n m U hU S hS =
    measure_restrict gamma O.
  apply: funext=> B.
  rewrite (@CurrentOpenAmbientVariation.laws R h2 n m U hU S hS B).
  rewrite (current_measurable_restriction_variation hS) /measure_restrict.
  rewrite /gamma (@CurrentOpenAmbientVariation.laws R h2 n m U hU T hT).
  by congr mu; apply/seteqP; split=> z [].
split.
  rewrite (@current_measurable_restriction_mass R h2 n m U hU T hT A hA).
  apply: le_lt_trans hMT.
  rewrite (current_represented_mass_total hT).
  exact: (measure_mono hm (@subsetT _ _)).
exists hS; rewrite /= hGamma.
split.
  split.
    split; first exact: measure_restrict_is_measure.
    have [W [hW hIncl]] := hCount.2.
    exists W; split=> //.
    rewrite /measure_almost_included /measure_restrict.
    apply/eqP; rewrite eq_le (measure_nonnegative hmG) andbT.
    rewrite -hIncl; exact: (measure_mono hmG (@subIsetr _ _ _)).
  apply: le_lt_trans hFinite.
  exact: (measure_mono hmG (@subIsetr _ _ _)).
have hAll := measure_almost_everywhere_and hm hAE
  (measure_almost_everywhere_and hm
    (current_orientation_normalised_agreement hT)
    (normalised_distribution_density_unit_norm
      (@NormalisedCurrent.laws R h2 n m U hU T hT))).
have hmA := measure_restrict_is_measure hm A.
have hAllA := measure_almost_everywhere_and hmA
  (measure_restrict_almost_everywhere hm A hAll)
  (measure_almost_everywhere_and hmA
    (measure_restrict_almost_everywhere_set hm A)
    (measure_almost_everywhere_and hmA
      (rectifiable_current_open_restriction_orientation hS)
      (eq_ind _ (fun nu => measure_almost_everywhere nu _)
        (current_orientation_normalised_agreement hS) _
        (current_measurable_restriction_variation hS)))).
rewrite (current_measurable_restriction_variation hS).
apply: (measure_almost_everywhere_mono hmA _ hAllA).
move=> x [[[v [q [hv [hSimple [hq [hDensity hTangent]]]]]] [hk hUnit]]
  [hx [hkS hOrS]]].
have hvk : v = k x.
  exact: (partial_function_single_valued hv hk).
have hkSx := hkS hUnit hx.
exists v, q; split.
  by rewrite hvk -hkSx.
split=> //; split=> //; split.
  exact: (metric_density_open_restrict_graph m _ _ hO hx).2 hDensity.
by rewrite approximate_tangent_cone_open_restrict.
Qed.
End AdmissibleDeformationRectifiableRestriction.
