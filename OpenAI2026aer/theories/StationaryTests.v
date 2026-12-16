(** OpenAI (2026), introduction, (1.1), and blueprint lt:new-class-one.
    A smooth field supported in the open set is a test on a compact
    restriction containing its support in the interior. Approximation
    then gives the identity for compactly supported fields of class one. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric HilbertFormCompactness MetricSubsetBackground InnerProductUP
  HomInner Bilinear NormMetric NormClassOneUP SmoothCompactSet
  EuclideanCellBoxApproximation EuclideanClosedSupportTubeNorm EuclideanDistributionMeasureContext
  MeasureUP MeasureBasic MeasureAlmostBasic MeasureRestriction MeasurePushforward
  MeasureIntegralUP SummableRealFunctionUP MeasureIntegralUniqueness RadonMeasureUP RadonBorelRegularity
  PushforwardMeasurableSets MeasureFamilySupremum MeasureFamilySupremumUP
  ExtendedRealBoundsUP.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds AllardFirstVariation
  AllardFirstVariationFunctional AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalLimitStationary AllardLocalIntegralAgreement AllardRadialSmoothLocalisation
  AllardWeakTopology.
From MK2 Require Import HeightClassOneStationarity HeightStationaryRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryTests.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation XN := (real_norm_metric_space hN).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation support g := (closure [set x : X | g x <> (0 : E)]).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation cut C := (@allard_local_base_cut R n k U V C).
Local Notation test := (@has_simplified_first_variation_value R n k).
Local Notation dv := (@simplified_first_variation_integrand R n k).
Hypotheses (open_U : open U) (is_V : allard_local_varifold V).

(** Source for [aer_compact_bundle_mass]: blueprint lt:new-class-one.
    The Grassmannian is compact. *)
Lemma aer_compact_bundle_mass (C : set X) :
  compact C -> C `<=` U ->
  measure_measurable ambient (pi @^-1` C) /\ ambient (pi @^-1` C) \is a fin_num.
Proof.
move=> compact_C C_U.
have compact_pre := @allard_local_compact_preimage R n k U C compact_C C_U.
split.
- apply: pushforward_measurable_from_preimage.
  exact: (@radon_compact_measurable R L V is_V.1 is_V.2 _ compact_pre).
rewrite /allard_local_to_ambient /measure_pushforward ge0_fin_numE.
- exact: (@radon_compact_finite R L V is_V.2 _ compact_pre).
exact: measure_nonnegative is_V.1 _.
Qed.

(** Source for [aer_stationary_test_cut]: blueprint lt:new-class-one,
    eq:lt:co:smooth. The extension to the ambient bundle need not be
    finite near the boundary of the domain. *)
Lemma aer_stationary_test_cut (C : set X) (g : E -> E) (D : E -> Hom E E) :
  compact C -> C `<=` U -> is_first_variation_test_field setT g D ->
  support g `<=` C -> (test ambient D 0%E <-> first_variation (cut C) D = 0).
Proof.
move=> compact_C C_U smooth supported.
have measure_V := measure_pushforward_is_measure (set_val : L -> GB) is_V.1.
have is_cut := allard_local_base_cut_varifold is_V compact_C C_U.
have off_C (z : GB) : ~ (pi @^-1` C) z -> dv D z = 0.
  move=> outside; rewrite /simplified_first_variation_integrand.
  rewrite (test_field_differential_support smooth).
  - exact: (bil0l (inner_bilinear (hom_inner_productP _ _ _))).
  by move=> in_support; apply: outside; exact: supported.
have agree := @allard_integral_on_support R GB (pi @^-1` C) (dv D)
  ambient measure_V (aer_compact_bundle_mass compact_C C_U).1 off_C 0%E.
have value := first_variation_integral is_cut smooth.
split.
- by move=> integral; exact: EFin_inj (measure_integral_unique value (agree.1 integral)).
by move=> zero; apply: agree.2; rewrite zero in value.
Qed.

(** Source for [aer_stationary_smooth_iff]: OpenAI (2026), (1.1),
    restricted to smooth test fields, and Allard (1972), 4.2, pp. 434–435. *)
Theorem aer_stationary_smooth_iff :
  variation U = 0%E <->
    forall (g : E -> E) (D : E -> Hom E E), is_first_variation_test_field setT g D ->
      support g `<=` U -> test ambient D 0%E.
Proof.
split.
- move=> stationary g D smooth supported.
  have [chi [Dchi [H [C [M [[open_H [sub plateau]] [compact_C [C_U off]] _ _ _]]]]]] :=
    allard_radial_smooth_localisation open_U (test_field_support_compact smooth) supported.
  have H_C : H `<=` C.
    move=> x Hx; apply: contrapT=> outside.
    by move: (plateau x Hx); rewrite (off x outside).1=> /eqP; rewrite eq_sym oner_eq0.
  have inside : support g `<=` interior C.
    by move=> x sx; exact: filterS H_C (open_nbhs_nbhs (conj open_H (sub x sx))).
  apply: (aer_stationary_test_cut compact_C C_U smooth (subset_trans sub H_C)).2.
  have [b [b0 bounded]] := test_field_bounded smooth.
  have is_cut := allard_local_base_cut_varifold is_V compact_C C_U.
  have bound := first_variation_bound is_cut smooth inside b0 bounded.
  have null := measure_null_subset (allard_local_total_first_variation_is_measure is_V)
    (subset_trans (@interior_subset X C) C_U) stationary.
  move: bound; rewrite -(total_first_variation_open _ (open_interior C))
    -(allard_local_total_first_variationE is_V compact_C C_U (@subset_refl X (interior C)))
    null mule0 lee_fin normr_le0.
  by move=> /eqP.
move=> vanishes; apply/eqP.
rewrite eq_le (measure_nonnegative (allard_local_total_first_variation_is_measure is_V)) andbT.
apply: (extended_real_supremum_least (measure_family_supremum_specification _ _ _)).
move=> _ [C [[compact_C C_U] ->]].
rewrite /measure_restrict.
apply: le_trans (total_first_variation_mono _ (@subIsetl X (interior C) U)) _.
rewrite (total_first_variation_open _ (open_interior C)).
apply: ge_ereal_sup=> _ [g [D [[smooth supported _] ->]]].
have sub := subset_trans supported (@interior_subset X C).
have zero := (aer_stationary_test_cut compact_C C_U smooth sub).1
  (vanishes _ _ smooth (subset_trans sub C_U)).
by rewrite zero.
Qed.

(** Source for [aer_class_one_stationarity]: blueprint lt:new-class-one.
    The derivative outside the open test domain is extended by zero. *)
Theorem aer_class_one_stationarity (G : set X) (g : E -> E)
    (D : E -> Hom E E) (K : smooth_compact_set hN G) :
  variation U = 0%E -> open G -> G `<=` U ->
  is_norm_class_one_field N N G g D ->
  (forall x, ~ smooth_compact_carrier K x -> g x = 0) ->
  test ambient (mk2_height_extend_differential G D) 0%E.
Proof.
move=> stationary open_G G_U class_one off.
have open_N : @open XN G.
  exact: (@open_comp XN X id G
    (fun x _ => @euclidean_distribution_norm_to_inner R n x) open_G).
have measure_V := measure_pushforward_is_measure (set_val : L -> GB) is_V.1.
apply: (@mk2_height_class_one_stationarity R n k ambient G g D K measure_V
  open_N _ _ class_one off).
- move=> C; apply: aer_compact_bundle_mass.
  + exact: (inner_norm_compact_topology_iff IP _).2 (smooth_compact_is_compact C).
  exact: subset_trans (smooth_compact_in_domain C) G_U.
move=> f Df test_f.
have [extended inside] := mk2_height_extend_test_field test_f.
apply: (aer_stationary_smooth_iff.1 stationary _ _ extended).
rewrite -(@euclidean_inner_norm_closure R n).
by move=> x hx; exact: G_U x (inside x (conj Logic.I hx)).
Qed.
End StationaryTests.
