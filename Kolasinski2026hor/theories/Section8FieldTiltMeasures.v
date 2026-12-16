(** MK2, proof of Lemma 8.2(u)(b)(c), pp. 37–38. The two tilt measures
    of the proof of 8.2(r) with the fixed plane T replaced by a plane
    field [tau], as Tan(Sigma, w(p(xi))) replaces T in the proof of
    8.2(u). For a continuous field they are Radon measures, the squared
    tilt bound obtained from Hölder's inequality and 8.2(3) holds on
    compact sets, and the Hilbert tilts of two fields differ on a compact
    set by at most the weight times a pointwise bound for the difference
    of the fields. Two fields that agree on a set give the same tilt
    measures of its subsets. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype
  num_normedtype pseudometric_normed_Zmodule normed_module subtype_topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates Hom HomInner HomSpaceTopology EuclideanHomOperator
  InnerMetric InnerNorm InnerNormInequalities InnerNormedTopology FiniteNormContinuity
  MetricSubsetBackground MeasureUP MeasureBasic MeasureDensity MeasureDensityUP
  MeasurePushforward SummableRealFunctionUP RadonMeasureUP RadonBorelRegularity
  ContinuousRadonDensity RadonProperPushforward MeasureRestriction MeasureSubsetIntegral
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureNonnegativeIntegral RestrictedUpperIntegral RestrictedFunctionMeasurability
  SummableRealNormed TotalScalarLpUP NormMetric RealNormUP MeasureCharacteristicIntegral
  CharacteristicFunctionUP SummableRealArithmetic MeasureIntegralComparison
  RealTotalCharacteristicBounds MeasureBoundGraphEquivalence PartialZeroExtension
  PartialFunctionUP PartialFunctionExtensionality MeasureSplit PartialExtendedOrderLoci
  MeasureAlmostUP.
From Allard Require Import AllardOrthogonalProjectors AllardGrassmann AllardVarifolds
  AllardHomInnerProduct
  AllardImageVarifoldMaps AllardImageVarifoldConstruction.
From MK2 Require Import ProjectionHilbertTilt SquaredTiltHolder Section8TiltMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Section8FieldTiltMeasures.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation basis := (@coordinate_basisP R n).
Local Notation Q := (hom_inner_productP P P basis).
Local Notation X := (inner_metric_space P).
Local Notation Y := (inner_metric_space Q).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation Hilbert := (inner_norm Q).
Local Notation operator := (@euclidean_operator_norm R n n).
Local Notation proj := (is_orthogonal_projector P basis m).

Section Weights.
Variable tau : X -> H.

(** Source for [mk2_field_hilbert_tilt_weight]: the integrand
    |S_nat - Tan(Sigma, w(p(xi)))_nat| of MK2, Lemma 8.2(u)(b), p. 35,
    for a general plane field. Definition. *)
Definition mk2_field_hilbert_tilt_weight (z : GB) : R :=
  Hilbert ((set_val z.2 : H) - tau z.1).

(** Source for [mk2_field_squared_tilt_weight]: the integrand
    ||S_nat - Tan(Sigma, w(p(xi)))_nat||^2 of MK2, Lemma 8.2(u)(c),
    p. 35, for a general plane field. Definition. *)
Definition mk2_field_squared_tilt_weight (z : GB) : R :=
  operator ((set_val z.2 : H) - tau z.1)^+2.

Definition mk2_field_hilbert_tilt (V : set GB -> \bar R) : set X -> \bar R :=
  measure_pushforward pi
    (measure_with_density V (real_total_integrand mk2_field_hilbert_tilt_weight)).

Definition mk2_field_squared_tilt (V : set GB -> \bar R) : set X -> \bar R :=
  measure_pushforward pi
    (measure_with_density V (real_total_integrand mk2_field_squared_tilt_weight)).

Hypothesis continuous_tau : continuous (fun x : X => (tau x : Y)).

Local Lemma field_difference_continuous :
  continuous (fun z : GB => ((set_val z.2 : H) - tau z.1 : Y)).
Proof.
have plane : continuous (fun z : GB => (set_val z.2 : Y)).
  move=> z.
  exact: (continuous_comp (@grassmann_bundle_plane_continuous R n m z)
    (@metric_subset_inclusion_continuous R Y (orthogonal_projectors R n m) z.2)).
have field : continuous (fun z : GB => (tau z.1 : Y)).
  move=> z.
  have h := continuous_comp (@grassmann_bundle_point_continuous R n m z)
    (@continuous_tau (pi z)).
  exact: h.
move=> z.
apply: (@cvgB R [the pseudoMetricNormedZmodType R of Y]).
- exact: plane z.
- exact: field z.
Qed.

Lemma mk2_field_hilbert_tilt_weight_continuous :
  continuous (mk2_field_hilbert_tilt_weight : GB -> R^o).
Proof.
apply: (continuous_function_composition field_difference_continuous).
have hilbert_continuous : continuous (fun y : Y => (`|y| : R^o)).
  exact: norm_continuous.
exact hilbert_continuous.
Qed.

Lemma mk2_field_squared_tilt_weight_continuous :
  continuous (mk2_field_squared_tilt_weight : GB -> R^o).
Proof.
have operator_continuous : continuous (fun y : Y => (operator y : R^o)).
  apply: (@seminorm_inner_bound_continuous R H _ Q operator
    (euclidean_operator_norm_is_norm R n n).1 1 ler01)=> y.
  by rewrite mul1r; exact: (allard_2_2_norm_comparison P P basis y).1.
have norm_difference := continuous_function_composition field_difference_continuous
  operator_continuous.
have -> : (mk2_field_squared_tilt_weight : GB -> R^o) =
    (fun z : GB => operator ((set_val z.2 : H) - tau z.1) *
      operator ((set_val z.2 : H) - tau z.1)).
  by apply: funext=> z; rewrite /mk2_field_squared_tilt_weight expr2.
move=> z.
exact: (cvgM (norm_difference z) (norm_difference z)).
Qed.

End Weights.

Local Lemma field_density_pushforward_radon (V : set GB -> \bar R) (w : GB -> R^o) :
  is_varifold V -> continuous w -> (forall z, 0 <= w z) ->
  is_measure (measure_pushforward pi (measure_with_density V (real_total_integrand w))) /\
  is_radon_measure
    (measure_pushforward pi (measure_with_density V (real_total_integrand w))).
Proof.
move=> [measure_V radon_V] continuous_w nonnegative_w.
have measure_density := @measure_with_density_is_measure R GB V measure_V _
  (@continuous_radon_density_nonnegative R GB V measure_V w nonnegative_w).
have radon_density : is_radon_measure (measure_with_density V (real_total_integrand w)).
  apply: (@continuous_radon_density_radon R GB V measure_V radon_V w
    continuous_w nonnegative_w (@grassmann_bundle_closed_layer R n m)
    (@grassmann_bundle_open_layer R n m)
    (@grassmann_bundle_closed_layer_compact R n m)
    (@grassmann_bundle_open_layer_open R n m)).
  - move=> j z hz; exact: ltW.
  - move=> z hz; have [j _ hj] := @grassmann_bundle_open_layer_cover R n m z hz.
    by exists j => //; exact: ltW.
  - exact: (@grassmann_bundle_open_layer_cover R n m).
split; first exact: measure_pushforward_is_measure.
exact: (proper_continuous_radon_pushforward measure_density radon_density
  (@euclidean_metric_hausdorff R n) (@euclidean_metric_locally_compact R n)
  (@grassmann_bundle_point_continuous R n m) (@grassmann_bundle_point_proper R n m)).
Qed.

(** Source for [mk2_field_tilt_radon]: the measures of the integrals in
    MK2, Lemma 8.2(u)(b)(c), p. 35, for a continuous plane field, as in
    the proof of 8.2(r). Supporting lemma. *)
Theorem mk2_field_tilt_radon (tau : X -> H) (V : set GB -> \bar R) :
  continuous (fun x : X => (tau x : Y)) -> is_varifold V ->
  (is_measure (mk2_field_hilbert_tilt tau V) /\
    is_radon_measure (mk2_field_hilbert_tilt tau V)) /\
  (is_measure (mk2_field_squared_tilt tau V) /\
    is_radon_measure (mk2_field_squared_tilt tau V)).
Proof.
move=> continuous_tau is_V; split.
- apply: (field_density_pushforward_radon is_V
    (mk2_field_hilbert_tilt_weight_continuous continuous_tau)).
  by move=> z; exact: inner_norm_nonnegative.
- apply: (field_density_pushforward_radon is_V
    (mk2_field_squared_tilt_weight_continuous continuous_tau)).
  by move=> z; exact: sqr_ge0.
Qed.

Lemma mk2_field_tilt_measures (tau : X -> H) (V : set GB -> \bar R) :
  is_measure V ->
  is_measure (mk2_field_hilbert_tilt tau V) /\ is_measure (mk2_field_squared_tilt tau V).
Proof.
move=> measure_V.
have density (w : GB -> R) : (forall z, 0 <= w z) ->
    is_measure (measure_pushforward pi (measure_with_density V (real_total_integrand w))).
  move=> nonnegative_w; apply: measure_pushforward_is_measure.
  exact: (@measure_with_density_is_measure R GB V measure_V _
    (@continuous_radon_density_nonnegative R GB V measure_V w nonnegative_w)).
split; first by apply: density=> z; exact: inner_norm_nonnegative.
by apply: density=> z; exact: sqr_ge0.
Qed.

Lemma mk2_field_tilt_constant (T : projection_grassmann R n m) (V : set GB -> \bar R) :
  mk2_field_hilbert_tilt (fun _ => set_val T) V = mk2_hilbert_tilt T V /\
  mk2_field_squared_tilt (fun _ => set_val T) V = mk2_squared_tilt T V.
Proof. by []. Qed.

(** Source for [mk2_field_tilt_agreement]: the integrals in MK2,
    Lemma 8.2(u)(b)(c), p. 35, only involve the field on the domain of
    integration. Supporting lemma. *)
Lemma mk2_field_tilt_agreement (tau sigma : X -> H) (V : set GB -> \bar R) (A : set X) :
  (forall x, A x -> tau x = sigma x) ->
  mk2_field_hilbert_tilt tau V A = mk2_field_hilbert_tilt sigma V A /\
  mk2_field_squared_tilt tau V A = mk2_field_squared_tilt sigma V A.
Proof.
move=> agree.
have local (w v : GB -> R) : (forall z, A z.1 -> w z = v z) ->
    measure_with_density V (real_total_integrand w) (pi @^-1` A) =
    measure_with_density V (real_total_integrand v) (pi @^-1` A).
  move=> same.
  rewrite !(measure_with_density_laws V _ (pi @^-1` A)) /measure_subset_upper_integral.
  apply: measure_upper_integral_graph_equivalent=> z a.
  rewrite !partial_function_zero_extension_graph !real_total_integrand_graph.
  case: (pselect (A z.1))=> hz.
  - by rewrite (same z hz).
  - split.
    + case=> [[inside _]|outside]; first by exfalso; exact: hz inside.
      by right.
    + case=> [[inside _]|outside]; first by exfalso; exact: hz inside.
      by right.
split; apply: local=> z hz; by rewrite /mk2_field_hilbert_tilt_weight
  /mk2_field_squared_tilt_weight (agree _ hz).
Qed.

Section FieldTiltBallBound.
Variables (V : set GB -> \bar R).
Hypothesis is_V : is_varifold V.
Variable C : set X.
Hypothesis compact_C : compact C.
Local Notation A := (pi @^-1` C).
Local Notation nu := (measure_restrict V A).
Local Notation density w := (measure_with_density V (real_total_integrand w)).

Local Lemma compact_preimage : compact A.
Proof. exact: grassmann_bundle_point_proper compact_C. Qed.

Lemma mk2_restricted_field_integral (w : GB -> R^o) :
  continuous w -> (forall z, 0 <= w z) ->
  is_measure_integral nu (real_total_integrand w) (fine (density w A))%:E /\
  0 <= fine (density w A).
Proof.
move=> continuous_w nonnegative_w.
have [measure_V radon_V] := is_V.
have measure_nu := measure_restrict_is_measure measure_V A.
have measurable_A : measure_measurable V A.
  exact: (radon_compact_measurable measure_V radon_V compact_preimage).
have measurable_w := @continuous_radon_density_measurable R GB V measure_V radon_V w
  continuous_w.
have measurable_restricted := measurable_function_for_restricted_measure measure_V A
  measurable_w.
have nonnegative_restricted := @continuous_radon_density_nonnegative R GB nu
  measure_nu w nonnegative_w.
have [integral nonnegative] := nonnegative_measurable_function_integral measure_nu
  measurable_restricted nonnegative_restricted.
have value := measure_upper_integral_unique (measure_upper_integral_specification _ _)
  integral.2.1.
rewrite (restricted_upper_integral_zero_extension measure_V (real_total_integrand w)
  measurable_A) -/(measure_subset_upper_integral V A (real_total_integrand w))
  -(measure_with_density_laws V (real_total_integrand w) A) in value.
rewrite -value in integral nonnegative.
have finite := @continuous_radon_density_compact_finite R GB V measure_V radon_V w
  continuous_w A compact_preimage.
have finite_density : density w A \is a fin_num by rewrite (ge0_fin_numE nonnegative).
by rewrite fineK //; split; last exact: fine_ge0.
Qed.

Local Lemma restricted_mass : nu setT = (fine (varifold_weight V C))%:E.
Proof.
have [measure_V radon_V] := is_V.
have finite : V A \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_V A)).
  exact: (@radon_compact_finite R GB V radon_V A compact_preimage).
by rewrite /measure_restrict setIT /varifold_weight fineK.
Qed.

(** Source for [mk2_field_squared_tilt_bound]: the squared tilt bound of
    the proof of MK2, Lemma 8.2(r), p. 37, from Hölder's inequality and
    8.2(3), with the plane field in place of T, as in the proof of
    8.2(u)(c), p. 38. Supporting lemma. *)
Theorem mk2_field_squared_tilt_bound (tau : X -> H) :
  continuous (fun x : X => (tau x : Y)) -> (forall x, proj (tau x)) ->
  fine (mk2_field_hilbert_tilt tau V C)^+2 <=
  2 * m%:R * fine (varifold_weight V C) * fine (mk2_field_squared_tilt tau V C).
Proof.
move=> continuous_tau projector_tau.
have [measure_V radon_V] := is_V.
have measure_nu := measure_restrict_is_measure measure_V A.
pose hilbert_weight := mk2_field_hilbert_tilt_weight tau.
pose squared_weight := mk2_field_squared_tilt_weight tau.
have hilbert_nonnegative z : 0 <= hilbert_weight z := inner_norm_nonnegative _ _.
have hilbert_continuous := mk2_field_hilbert_tilt_weight_continuous continuous_tau.
have [integral_hilbert _] := mk2_restricted_field_integral
  hilbert_continuous hilbert_nonnegative.
have continuous_square : continuous (fun z : GB => (hilbert_weight z)^+2 : R^o).
  have -> : (fun z : GB => (hilbert_weight z)^+2 : R^o) =
      (fun z : GB => (hilbert_weight z * hilbert_weight z : R^o)).
    by apply: funext=> z; rewrite expr2.
  move=> z; exact: (cvgM (hilbert_continuous z) (hilbert_continuous z)).
have [integral_hilbert_square nonnegative_hilbert_square] :=
  mk2_restricted_field_integral continuous_square (fun z => sqr_ge0 (hilbert_weight z)).
have [integral_squared _] := mk2_restricted_field_integral
  (mk2_field_squared_tilt_weight_continuous continuous_tau) (fun z => sqr_ge0 _).
have measurable_hilbert := real_integrand_measurable_scalar_norm measure_nu
  integral_hilbert.1.
have pointwise z : (hilbert_weight z)^+2 <= 2 * m%:R * squared_weight z.
  exact: (mk2_8_2_projector_hilbert_bound (projection_grassmannP z.2)
    (projector_tau z.1)).
exact: (mk2_integrated_squared_tilt_comparison measure_nu restricted_mass
  measurable_hilbert hilbert_nonnegative nonnegative_hilbert_square integral_hilbert
  integral_hilbert_square integral_squared pointwise).
Qed.

(** Source for [mk2_field_hilbert_tilt_compare]: the inequality
    int |S_nat - T_nat| <= int |S_nat - Tan(Sigma,w(p(xi)))_nat| +
    (gamma/2) ||V||(B(z,rho)) of the proof of MK2, Lemma 8.2(u)(b), p. 38,
    for two continuous plane fields whose difference has Hilbert norm at
    most c. Supporting lemma. *)
Theorem mk2_field_hilbert_tilt_compare (tau sigma : X -> H) (c : R) :
  continuous (fun x : X => (tau x : Y)) -> continuous (fun x : X => (sigma x : Y)) ->
  (forall x, Hilbert (tau x - sigma x) <= c) ->
  fine (mk2_field_hilbert_tilt tau V C) <=
  fine (mk2_field_hilbert_tilt sigma V C) + c * fine (varifold_weight V C).
Proof.
move=> continuous_tau continuous_sigma bound.
have [measure_V radon_V] := is_V.
have measure_nu := measure_restrict_is_measure measure_V A.
have [integral_tau _] := mk2_restricted_field_integral
  (mk2_field_hilbert_tilt_weight_continuous continuous_tau)
  (fun z => inner_norm_nonnegative _ _).
have [integral_sigma _] := mk2_restricted_field_integral
  (mk2_field_hilbert_tilt_weight_continuous continuous_sigma)
  (fun z => inner_norm_nonnegative _ _).
pose one := fun _ : GB => (1 : R).
have characteristic : is_characteristic_function (@setT GB) one.
  by constructor=> [x _ //| x impossible]; exfalso; exact: impossible I.
have integral_one := @measure_characteristic_integral R GB nu measure_nu setT one
  characteristic (measure_measurable_whole measure_nu).
rewrite restricted_mass in integral_one.
have integral_constant := real_total_integral_scale measure_nu c integral_one.
have integral_sum := real_total_integral_add measure_nu integral_sigma integral_constant.
have pointwise : measure_almost_everywhere nu
    (partial_extended_le_locus (real_total_integrand (mk2_field_hilbert_tilt_weight tau))
      (real_total_integrand (fun z => mk2_field_hilbert_tilt_weight sigma z + c * one z))).
  apply: real_total_pointwise_order_almost=> // z.
  rewrite /mk2_field_hilbert_tilt_weight /one mulr1.
  have split_z : (set_val z.2 : H) - tau z.1 =
      ((set_val z.2 : H) - sigma z.1) + (sigma z.1 - tau z.1).
    by rewrite addrA subrK.
  rewrite split_z; apply: le_trans (inner_norm_triangle Q _ _) _.
  apply: lerD=> //.
  by rewrite -inner_normN opprB; exact: bound.
have := measure_integral_monotone measure_nu integral_tau integral_sum pointwise.
by rewrite lee_fin.
Qed.

End FieldTiltBallBound.

End Section8FieldTiltMeasures.
