(** Allard (1972), proof of 4.6(3), p. 438, in 5.3.
    For a varifold carried by one plane, the stationary
    tangential tests are precisely the derivatives of
    the weight in its orthonormal coordinates. Apply
    distributional constancy on the connected plane part. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerConvex
  HilbertFormCompactness Hom FiniteCoordinates RealNormUP NormMetric NormRegularity NormDifferentialUP NormClassOneUP
  NormConvexConnected EllipticScalarGradient MeasureUP MeasureBasic MeasurePushforward PushforwardIntegral
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAlmostEquality MeasureIntegralUniqueness
  PartialFunctionUP PartialFunctionPrecomposition RadonMeasureUP EuclideanLebesgueDimensions
  SummableRealFunctionUP CompactSupportFunctionUP HausdorffMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardFirstVariationFunctional
  AllardPlaneDiskVolume AllardStationaryPlaneTests AllardTangentialTestConstancy
  AllardTangentialMeasureConstancy AllardFlatTestExtension AllardFlatCoordinatesMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatStationaryConstancy.
Variables (R : realType) (n k : nat).
Local Notation IP j := (@euclidean_inner_productP R j).
Local Notation E j := (R_n R j).
Local Notation N j := (inner_norm (IP j)).
Local Notation hN j := (inner_norm_real_norm (IP j)).
Local Notation X j := (inner_metric_space (IP j)).
Local Notation F j := (real_norm_metric_space (hN j)).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (T : projection_grassmann R n k) (V : set GB -> \bar R).
Local Notation P := (set_val T : Hom (E n) (E n)).
Local Notation plane := [set x : X n | P x = x].
Local Notation mu := (varifold_weight V).
Local Notation H := (@hausdorff_measure R (X n) k).
Variable G : set (X n).

Theorem allard_4_6_3_linear_stationary_weight :
  is_varifold V -> open G -> is_inner_convex G -> G (0 : X n) -> is_stationary_in V G ->
  measure_almost_everywhere mu plane ->
  measure_almost_everywhere_on V (pi @^-1` G) [set z : GB | z.2 = T] ->
  @is_radon_measure R (F k) L ->
  exists c : R, 0 <= c /\ forall A, A `<=` G -> mu A = (c%:E * H (plane `&` A))%E.
Proof.
move=> is_V open_G convex_G origin_G stationary carried plane_ae radon_L.
have [s [a [inverse isometry factor fixed _]]] := allard_plane_isometric_coordinates T.
have [measure_mu radon_mu] := allard_3_1 is_V.
have measure_V := varifold_measure is_V.
have continuous_s := @allard_flat_coordinate_embedding_continuous R n k s isometry.
pose A := (s : F k -> X n) @^-1` G.
pose rho := measure_pushforward (a : X n -> F k) mu.
have measure_rho := measure_pushforward_is_measure (a : X n -> F k) measure_mu.
have planeE : [set x : X n | s (a x) = x] = plane.
  by apply/seteqP; split=> x; change (s (a x) = x -> P x = x) ||
    change (P x = x -> s (a x) = x); rewrite factor.
have carried_coordinates : measure_almost_everywhere mu [set x : X n | s (a x) = x].
  by rewrite planeE.
have radon_rho := @allard_flat_coordinate_radon R n k s a inverse isometry mu measure_mu radon_mu carried_coordinates.
have open_A : open A := (continuousP _).1 continuous_s _ open_G.
have connected_A : connected A.
  apply: (@norm_inner_convex_connected R (E k) (N k) (hN k)).
  move=> x y Ax Ay t t0 t1.
  change (G (s ((1-t)*:x+t*:y))); rewrite linearD !linearZ /=.
  exact: (convex_G (s x) (s y) Ax Ay t t0 t1).
have origin_A : A (0 : F k) by change (G (s 0)); rewrite linear0.
have integral_vanishes (K : set (F k)) (phi : E k -> R^o) :
    compact K -> K `<=` A -> norm_class_all_orders (hN k) hAbs setT phi ->
    (forall x, ~ K x -> phi x = 0) ->
    forall i : 'I_k, is_measure_integral rho
      (real_total_integrand (fun x => elliptic_scalar_gradient setT phi x (@coordinate_basis R k i))) 0%E.
  move=> compact_K K_A smooth_phi phi_off i.
  pose Dphi := elliptic_scalar_gradient setT phi.
  have [Dl class_phi] := (@norm_class_firstP R (E k) R^o (N k) abs (hN k) hAbs setT phi).1 (smooth_phi 1%N).
  have differential y : has_norm_differential (N k) abs setT phi y (Dphi y).
    have deriv := norm_class_one_differential class_phi (Logic.I : setT y).
    by rewrite /Dphi (elliptic_scalar_gradient_correct deriv).
  have image_G : (s : F k -> X n) @` K `<=` G by move=> x [y Ky <-]; exact: K_A _ Ky.
  have [psi [Dpsi [C [[compact_C C_G] smooth_psi diff_psi off_psi tangential]]]] :=
    @allard_4_6_extend_flat_test R n k s a inverse isometry G K phi Dphi
      open_G compact_K image_G smooth_phi differential phi_off.
  pose v := @coordinate_basis R k i.
  have test := @allard_stationary_plane_directional_integral R k n V T G C (s v) psi Dpsi
    is_V open_G stationary plane_ae (fixed v) compact_C C_G smooth_psi diff_psi
    (fun x outside => (off_psi x outside).1)
    (fun x outside => (off_psi x (fun Cx => outside (C_G x Cx))).2).
  pose f := real_total_integrand (fun y : F k => Dphi y v).
  pose coordinate (z : GB) : F k := a z.1.
  have carried_V : measure_almost_everywhere V [set z : GB | plane z.1] := carried.
  have same : measure_almost_equal V (real_total_integrand (fun z : GB => Dpsi z.1 (s v)))
      (partial_function_precompose coordinate f).
    apply: (measure_almost_everywhere_mono measure_V _ carried_V)=> z Hz.
    exists (Dphi (a z.1) v)%:E; split.
    - rewrite real_total_integrand_graph.
      have fixed_z : s (a z.1) = z.1 by rewrite -factor; exact: Hz.
      by rewrite -{1}fixed_z tangential.
    - change (partial_function_graph f (coordinate z) (Dphi (a z.1) v)%:E).
      by rewrite real_total_integrand_graph.
  have integrable := measure_integral_almost_equal measure_V test same.
  exact: (@measure_pushforward_integral_iff R GB (F k) V measure_V coordinate f integrable.1 0%E).1 integrable.
have [c const] := @allard_tangential_test_constancy R k rho A (0:E k)
  measure_rho radon_rho open_A connected_A origin_A integral_vanishes.
have tests (phi : F k -> R) : norm_class_all_orders (hN k) hAbs setT phi ->
    @compactly_supported_continuous_functions R (F k) phi -> real_function_support phi `<=` A ->
    radon_value rho phi = c * radon_value L phi.
  move=> smooth_phi compact_phi phi_A.
  have const_phi := const (real_function_support phi) phi (radon_value L phi)
    compact_phi.2 phi_A smooth_phi (fun x outside => real_function_zero_off_support outside)
    (@radon_value_integral R (F k) L (@euclidean_lebesgue_is_measure R k) radon_L phi compact_phi).
  exact: (@radon_valueP R (F k) rho phi _ const_phi).
have [c0 law] := @allard_constant_on_open_of_smooth_tests R k rho A c 0 measure_rho radon_rho
  radon_L open_A origin_A tests.
exists c; split=> // B B_G.
rewrite -planeE.
exact: (@allard_flat_coordinate_weight R n k s a inverse isometry mu G c
  measure_mu carried_coordinates law B B_G).
Qed.

End FlatStationaryConstancy.
