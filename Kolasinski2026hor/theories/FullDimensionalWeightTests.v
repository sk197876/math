(** MK2, proof of Theorem 10.8, eq:finite:full-dimension.
    In full dimension every tangent projector fixes every
    vector. Stationarity therefore annihilates each coordinate
    derivative as a test against the weight measure. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormRegularity NormClassOneUP
  NormClassOneDirectionalField SmoothCompactSet EllipticScalarGradient MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence PushforwardIntegral
  PartialFunctionUP PartialFunctionPrecomposition SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardFirstVariationFunctional
  AllardStationaryPlaneTests.
From MK2 Require Import FullDimensionalVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FullDimensionalWeightTests.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation X := (inner_metric_space IP).
Local Notation XN := (real_norm_metric_space hN).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation GB := (grassmann_bundle R n n).
Local Notation pi := (@grassmann_bundle_point R n n).
Variables (V : set GB -> \bar R) (G K : set X).

Theorem mk2_10_8_full_weight_annihilates_test_derivative (phi : E -> R^o) (v : E) :
  is_varifold V -> open G -> is_stationary_in V G ->
  compact K -> @compact XN K -> K `<=` G ->
  norm_class_all_orders hN hAbs setT phi -> (forall x, ~ K x -> phi x = 0) ->
  is_measure_integral (varifold_weight V)
    (real_total_integrand (fun x => elliptic_scalar_gradient setT phi x v)) 0%E.
Proof.
move=> is_V open_G stationary compact_K norm_compact_K K_G smooth off_K.
have measure_V := varifold_measure is_V.
have [T _] := @projection_grassmann_point R n n (leqnn n).
have all_planes : measure_almost_everywhere_on V (pi @^-1` G) [set z : GB | z.2 = T].
  apply: (measure_almost_everywhere_on_implication V _ _).2.
  apply: (measure_almost_everywhere_mono measure_V _ (measure_almost_everywhere_true measure_V))=> z _ _.
  apply: projection_grassmann_ext; apply: hom_ext=> x.
  by rewrite !mk2_10_8_full_projector_fix.
pose Dphi := elliptic_scalar_gradient setT phi.
have [D class_phi] := (@norm_class_firstP R E R^o N abs hN hAbs setT phi).1 (smooth 1%N).
have derivative x : has_norm_differential N abs setT phi x (Dphi x).
  have d := @norm_class_one_differential R E R^o N abs setT phi D class_phi x I.
  by rewrite /Dphi (elliptic_scalar_gradient_correct d).
pose C := @Build_smooth_compact_set R E N hN setT K (fun _ _ => I) norm_compact_K.
have off_G x : ~ G x -> Dphi x = 0.
  move=> outside.
  exact: (@norm_differential_zero_off_compact R E R^o N abs hN hAbs C phi Dphi
    off_K derivative x (fun Kx => outside (K_G _ Kx))).
have test := @allard_stationary_plane_directional_integral R n n V T G K v phi Dphi
  is_V open_G stationary all_planes (mk2_10_8_full_projector_fix T v)
  compact_K K_G smooth derivative off_K off_G.
pose F := real_total_integrand (fun x : X => Dphi x v).
have lifted : is_measure_integral V (partial_function_precompose pi F) 0%E.
  apply: (measure_integral_graph_equivalent _ test)=> z y.
  change (partial_function_graph (real_total_integrand (fun z : GB => Dphi z.1 v)) z y <->
    partial_function_graph F (pi z) y).
  by rewrite !real_total_integrand_graph.
exact: (@measure_pushforward_integral_iff R GB X V measure_V pi F lifted.1 0%E).1 lifted.
Qed.

End FullDimensionalWeightTests.
