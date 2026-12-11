(** Allard (1972), projection used in the proof of 6.3, p. 458.
    For the projection onto a k-plane, every nonzero weighted
    image has that plane as its second coordinate. The ambient
    projection need only be proper on the compact set carrying
    the restricted varifold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  EuclideanLinearJacobian CoveringFamilyUP LipschitzUP NormMetricScaleContinuity TopologicalProductMaps
  RadonMeasureUP MeasureUP MeasureBasic MeasureDensity MeasureDensityNullSets MeasurePushforward
  ContinuousRadonDensity RadonCarriedProperPushforward IsotropyGroupTopology MetricSubsetBackground
  SummableRealFunctionUP CompactPushforwardSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardOrthogonalProjectors
  AllardProjectionGapDecomposition AllardImageVarifoldMaps AllardImageVarifoldConstruction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactProjectionImage.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Variable T : GA.
Local Notation P := (set_val T : Hom E E).
Local Notation J := (image_bundle_jacobian (fun _ : E => P)).
Local Notation map := (fun z : GB => ((P z.1 : X),T) : GB).

Definition allard_compact_projection_image (V : set GB -> \bar R) :=
  measure_pushforward map (measure_with_density V (real_total_integrand J)).

Lemma allard_compact_projection_image_map_continuous : continuous map.
Proof.
have laws := projection_grassmannP T.
have proj_lip : continuous (fun x : X => (P x : X)).
  apply: (@metric_fixed_lipschitz_continuous R X X _ 1 ler01)=> x y.
  rewrite !inner_metric_distanceE mul1r -linearB.
  exact: (allard_projector_nonexpansion (orthogonal_projector_idempotent laws)
    (orthogonal_projector_symmetric laws) (x-y)).1.
apply: (@topological_pair_continuous GB X GA).
- exact: (continuous_function_composition (@grassmann_bundle_point_continuous R n k) proj_lip).
- exact: cst_continuous.
Qed.

Theorem allard_compact_projection_image_radon (V : set GB -> \bar R) (K : set GB) :
  is_varifold V -> compact K -> V (~` K) = 0%E ->
  is_varifold (allard_compact_projection_image V).
Proof.
move=> [measure_V radon_V] compact_K carried.
pose rho := measure_with_density V (real_total_integrand J).
have J0 (z : GB) : 0 <= J z by exact: euclidean_linear_jacobian_nonnegative.
have J_cont : continuous (J : GB -> R^o).
  apply: jacobian_param_continuous; first exact: cst_continuous.
  - exact: (continuous_function_composition (@grassmann_bundle_plane_continuous R n k)
      (@metric_subset_inclusion_continuous R _ _)).
  - by move=> z; exact: projection_grassmannP.
have measure_rho : is_measure rho.
  exact: (@measure_with_density_is_measure R GB V measure_V (real_total_integrand J)
    (@continuous_radon_density_nonnegative R GB V measure_V J J0)).
have radon_rho : is_radon_measure rho.
  apply: (@continuous_radon_density_radon R GB V measure_V radon_V J J_cont J0
    (@grassmann_bundle_closed_layer R n k) (@grassmann_bundle_open_layer R n k)
    (@grassmann_bundle_closed_layer_compact R n k) (@grassmann_bundle_open_layer_open R n k)).
  - by move=> j z hz; exact: ltW.
  - move=> z _; have [j _ hz] := @grassmann_bundle_open_layer_cover R n k z Logic.I.
    by exists j; [exact: I | exact: ltW hz].
  - exact: grassmann_bundle_open_layer_cover.
have carried_rho : rho (~` K) = 0%E.
  exact: (measure_density_null_set measure_V (measure_with_density_laws V _) carried).
have map_cont := allard_compact_projection_image_map_continuous.
pose KT := [the topologicalType of set_type K].
have compact_KT : @compact KT setT.
  have transfer := @set_type_compact_preimage GB K K compact_K (@subset_refl GB K).
  have -> : @setT KT = set_val @^-1` K.
    by apply/seteqP; split=> z // _; exact: set_valP z.
  exact: transfer.
have restricted_cont : continuous (fun z : KT => map (set_val z)).
  apply: continuous_function_composition _ map_cont.
  exact: set_type_val_continuous.
split; first exact: (@measure_pushforward_is_measure R GB GB map rho measure_rho).
apply: (@carried_proper_radon_pushforward R GB GB rho measure_rho radon_rho K carried_rho map
  map_cont (@metric_hausdorff R GB) (@grassmann_bundle_locally_compact R n k)).
exact: (@compact_source_continuous_map_proper KT GB _ compact_KT
  (@metric_hausdorff R GB) restricted_cont).
Qed.

Lemma allard_compact_projection_image_weight (V : set GB -> \bar R) (B : set X) :
  varifold_weight (allard_compact_projection_image V) B =
    measure_with_density V (real_total_integrand J) [set z : GB | B (P z.1)].
Proof. by []. Qed.

End CompactProjectionImage.
