(** Allard (1972), proof of 6.3, p. 458. The projected
    restricted varifolds converge weakly when the restrictions
    have a common compact carrier. Use a cutoff equal to one
    on that carrier in the pullback of a test function. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  EuclideanLinearJacobian CoveringFamilyUP MetricSubsetBackground RealMetricBackground
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP MeasureUP MeasureBasic
  MeasureDensity MeasureDensityTransfer ContinuousRadonDensity ContinuousRealIntegrandMeasurable RealFiniteDensityIntegral
  RadonWeightedPushforwardIntegral MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP SummableRealFunctionUP ExtendedRealOrderTopology
  CompactSupportFunctionUP CompactCutoffUP CompactCutoff.
From Allard Require Import AllardGrassmann AllardVarifolds AllardImageVarifoldMaps
  AllardImageVarifoldConstruction AllardCompactProjectionImage AllardWeakTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactProjectionWeak.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Variable T : GA.
Local Notation P := (set_val T : Hom E E).
Local Notation J := (image_bundle_jacobian (fun _ : E => P)).
Local Notation map := (fun z : GB => ((P z.1 : X),T) : GB).
Variable K : set GB.
Hypothesis compact_K : compact K.
Local Notation cut := (@compact_cutoff R GB K (@metric_hausdorff R GB)
  (@grassmann_bundle_locally_compact R n k) compact_K).
Local Notation pull f := (fun z : GB => cut z*(f (map z)*J z)).
Local Notation Cc := (@compactly_supported_continuous_functions R GB).

Local Lemma jacobian_continuous : continuous (J : GB -> R^o).
Proof.
apply: jacobian_param_continuous; first exact: cst_continuous.
- exact: (continuous_function_composition (@grassmann_bundle_plane_continuous R n k)
    (@metric_subset_inclusion_continuous R _ _)).
- by move=> z; exact: projection_grassmannP.
Qed.

Local Lemma projected_test_compact f : Cc f -> Cc (pull f).
Proof.
move=> [f_cont _].
have cutoff := @compact_cutoff_specification R GB K (@metric_hausdorff R GB)
  (@grassmann_bundle_locally_compact R n k) compact_K.
have [cut_cont cut_compact] := compact_cutoff_function cutoff.
split.
- have compose_cont : continuous (fun z : GB => (f (map z) : R^o)).
    exact: (continuous_function_composition (@allard_compact_projection_image_map_continuous R n k T) f_cont).
  have product_cont : continuous (fun q : GB => (f (map q)*J q : R^o)).
    move=> z; exact (@continuousM R GB (fun q => f (map q)) J z (compose_cont z) (@jacobian_continuous z)).
  move=> z; exact (@continuousM R GB cut (fun q => f (map q)*J q) z (cut_cont z) (product_cont z)).
- have vanish z : ~ (@real_function_support R GB cut) z -> pull f z = 0.
    by move=> no; rewrite (@real_function_zero_off_support R GB cut z no) mul0r.
  exact (@real_function_compact_support_in_closed_set R GB (pull f) (real_function_support cut)
    cut_compact (@real_function_support_closed R GB cut) vanish).
Qed.

Local Lemma projected_test_value (V : set GB -> \bar R) f :
  is_varifold V -> V (~` K) = 0%E -> Cc f ->
  radon_value (allard_compact_projection_image T V) f = radon_value V (pull f).
Proof.
move=> hV carried hf; have [measure_V radon_V] := hV.
have image_radon := @allard_compact_projection_image_radon R n k T V K hV compact_K carried.
pose rho := measure_with_density V (real_total_integrand J).
have rho_laws := measure_with_density_laws V (real_total_integrand J).
have J0 (z : GB) : 0 <= J z by exact: euclidean_linear_jacobian_nonnegative.
have J_nonnegative := @continuous_radon_density_nonnegative R GB V measure_V J J0.
have J_meas := @continuous_radon_density_measurable R GB V measure_V radon_V J jacobian_continuous.
have measure_rho := measure_with_density_is_measure measure_V J_nonnegative.
have pull_cont : continuous (fun z : GB => (f (map z) : R^o)).
  exact: (continuous_function_composition (@allard_compact_projection_image_map_continuous R n k T) hf.1).
have pull_meas := @continuous_real_integrand_measurable R GB V (fun z => f (map z)) measure_V
  (radon_borel_regular measure_V radon_V) pull_cont.
have pull_meas_rho := @measure_density_measurable_function R GB (extended_real_line R)
  V rho measure_V (real_total_integrand J) _ rho_laws J_nonnegative pull_meas.
have target_int := radon_value_integral (varifold_measure image_radon) (varifold_radon image_radon) hf.
have rho_int := (@real_total_pushforward_integral_iff R GB GB rho measure_rho map f pull_meas_rho _).2 target_int.
have V_int := (@real_finite_density_integral_iff R GB V rho measure_V J _
  rho_laws J_meas J_nonnegative pull_meas _).1 rho_int.
apply: esym; apply: radon_valueP.
apply: (measure_integral_almost_equal measure_V V_int).
apply: (@measure_almost_everywhere_mono R GB V measure_V K _ _ carried).
move=> z hz; exists (f (map z)*J z)%:E; split; rewrite real_total_integrand_graph //.
have cut_laws := @compact_cutoff_specification R GB K (@metric_hausdorff R GB)
  (@grassmann_bundle_locally_compact R n k) compact_K.
by rewrite (compact_cutoff_on_set cut_laws hz) mul1r.
Qed.

Theorem allard_compact_projection_image_weak (V_ : nat -> set GB -> \bar R) (V : set GB -> \bar R) :
  (forall i, is_varifold (V_ i)) -> is_varifold V ->
  (forall i, V_ i (~` K) = 0%E) -> V (~` K) = 0%E ->
  (V_ : nat -> allard_weak_space R GB) @ \oo --> (V : allard_weak_space R GB) ->
  (fun i => (allard_compact_projection_image T (V_ i) : allard_weak_space R GB)) @ \oo -->
    (allard_compact_projection_image T V : allard_weak_space R GB).
Proof.
move=> varifold_V_ varifold_V carried_ carried weak.
apply/allard_2_6_2_b=> f hf.
have source := (allard_2_6_2_b V_ V).1 weak (pull f) (projected_test_compact hf).
have -> : (fun i => radon_value (allard_compact_projection_image T (V_ i)) f) =
    (fun i => radon_value (V_ i) (pull f)).
  by apply: funext=> i; exact: projected_test_value (varifold_V_ i) (carried_ i) hf.
by rewrite (projected_test_value varifold_V carried hf).
Qed.

End CompactProjectionWeak.
