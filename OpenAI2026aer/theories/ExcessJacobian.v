(** OpenAI (2026), Lemma 5.1. The signed error of a single sheet. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  TangentConeUP MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardProjectionContinuity AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightCurvatureSecondForm.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  TiltBlock TiltSpectrum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessJacobian.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable S : set X.
Variable U : set X.
Variable k : R.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation F := (fun z : L => p (pos z)).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Variable Xi : E -> J.
Variable D : E -> H.
Local Notation h := (@aer_mean_field R n Xi).
Local Notation dn := (@aer_normal_derivative R n m S D).
Variable curved : bool.

Hypotheses (tensor : @aer_reference_tensor R n m S Xi)
  (flat : curved = false -> forall y, S y -> forall u v, Xi y u v = 0)
  (mn : (m <= n)%N).
Local Notation M := ((2:R)^+m).
Local Notation e := (aer_tube_tilt tube).
Local Notation cost := (@aer_tube_weight R n m S U Xi D curved).
Local Notation K := (M+2*M^+2*k^+2).

(** Source for [aer_excess_jacobian]: blueprint ex:bottom,
    eq:ex:bottom-density. For a plane the shape operator
    contributes zero, even off the plane. *)
Theorem aer_excess_jacobian (P : E -> H) :
    is_norm_class_one_field N N U p P ->
    forall z : L,
      2*(1-@image_bundle_jacobian R n m P (inc z))-e z <=
      (e z)^+2 + K*cost z.
Proof.
move=> smooth z.
have uz : U (pos z) := set_valP z.
have d := norm_class_one_differential smooth uz.
have surface := aer_tube_manifold tube.
have sy := aer_tube_range tube uz.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S _ surface sy.
have mean := @aer_mean_field_value R n m S Xi mn surface tensor _ sy.
have zero : curved = false -> forall v w, norm_tangent_cone N S (F z) v ->
    norm_tangent_cone N S (F z) w -> b v w = 0.
  move=> eqn v w tv tw.
  have value := @flat eqn _ sy v w.
  by rewrite (@tensor _ sy b form) (height_projector_fixed surface sy tv)
    (height_projector_fixed surface sy tw) in value.
case ce: curved=> [|].
- have [_ _ signed] := @aer_tube_jacobian_uniform R n m S U k tube (pos z) uz
    (P (pos z)) d b (h (F z)) form mean mn (inc z).2 true `|(dn (F z) : HN)|
    (ltac:(by [])).
  apply: (le_trans signed); rewrite /aer_tube_weight /aer_reference_weight.
  have kn := addr_ge0 (exprn_ge0 m (ler0n R 2))
    (mulr_ge0 (mulr_ge0 (ler0n R 2) (sqr_ge0 M)) (sqr_ge0 k)).
  by apply: lerD; [exact: lexx|apply: (ler_wpM2l kn); rewrite lerDl sqr_ge0].
have [_ _ _ signed] := @aer_tube_jacobian R n m S U k tube (pos z) uz
  (P (pos z)) d b (h (F z)) form mean mn (inc z).2.
have vanished := @aer_flat_curvature_zero R n m S U k tube (pos z) uz b form (zero ce).
have small := @aer_tube_mean_bound R n m S U k tube (pos z) uz b (h (F z)) form mean.
rewrite vanished mulr0 in small.
have vanish : N (h (F z)) = 0 by apply/eqP; rewrite eq_le small inner_norm_nonnegative.
rewrite vanished vanish expr0n /= ?mul0r ?mulr0 ?addr0 ?mulr0 ?addr0 in signed.
apply: (le_trans signed); rewrite /aer_tube_weight /aer_reference_weight mulr0 addr0.
have sq := (aer_tilt_trace_square (ShapeTrace.aer_tangent_plane surface sy) (inc z).2).2.
by rewrite le_min in sq; exact (andP sq).2.
Qed.
End ExcessJacobian.
