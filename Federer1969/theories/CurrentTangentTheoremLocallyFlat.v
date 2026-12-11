(** Federer (1969), 4.3.17(1), p. 457. The density action for
    the actual tangent current belongs to the original local flat
    class in which the rescaled currents converge. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness ExteriorGrading CurrentSpaces
  CurrentDensityAction FlatCurrentsUP IntegralCurrentClassesUP
  CurrentOpenAmbientVariationSealed CurrentOrientationSealed
  EuclideanFullDomainMeasure HausdorffMeasure MetricDensities
  MeasureApproximateTangentUP MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction PartialFunctionUP CurrentTangentLocalMass
  CurrentTangentLocalFlat CurrentTangentRescaling CurrentTangentTheorem
  CurrentTangentLimitMembership.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentTheoremLocallyFlat.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation hH := (@hausdorff_measure_is_measure R IT m).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n setT hFull m).
Variable T : C.
Hypothesis hTR : @is_locally_rectifiable_current R h2 n setT hFull m T.
Local Notation hT := (@current_tangent_locally_rectifiable_representable
  R h2 n m hFull T hTR).
Local Notation Gamma := (@CurrentOpenAmbientVariation.value
  R h2 n m setT hFull T hT).
Local Notation orient := (@CurrentOrientation.value
  R h2 n m setT hFull T hT).
Local Notation E := [set b : IT | (0 < @upper_metric_density R XT m Gamma b)%E].

(** Source for [federer_4_3_17_1_locally_flat_limit]: the original
    oriented tangent action and local flat limit in Federer
    4.3.17(1), p. 457, with the limit's explicit membership. *)
Corollary federer_4_3_17_1_locally_flat_limit :
  measure_almost_everywhere_on H E [set b : IT |
    exists (d : R) (v : exterior_power X m) (P : C),
    0 < d /\
    partial_function_graph (@metric_density R XT m Gamma) b d%:E /\
    partial_function_graph orient (@euclidean_full_domain_point R n b) v /\
    @is_current_density_action R h2 n m
      (measure_restrict H (measure_approximate_tangent_cone hNX Gamma m b))
      (fun _ => d *: v) P /\
    @is_locally_flat_current R h2 n m setT hFull P /\
    @is_current_local_flat_limit_at_infinity R h2 n m
      (fun r hr => @current_tangent_rescale R h2 n m b r hr T) P].
Proof.
have h := @federer_4_3_17_1_locally_rectifiable R h2 n m T hTR.
apply: (@measure_almost_everywhere_on_implication R IT H _ _).2.
apply: (measure_almost_everywhere_mono hH _
  ((@measure_almost_everywhere_on_implication R IT H _ _).1 h)).
move=> b hb hE.
have [d [v [P [hd [hD [hOrient [hAct hLimit]]]]]]] := hb hE.
exists d, v, P; split; first exact hd.
split; first exact hD.
split; first exact hOrient.
split; first exact hAct.
split; last exact hLimit.
exact: (@current_tangent_rescale_limit_locally_flat R h2 n m T P b hTR
  hLimit).
Qed.
End CurrentTangentTheoremLocallyFlat.
