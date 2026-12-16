(** OpenAI (2026), Lemma 2.3(4), blueprint st:curved and lt:jacobian.
    The reference weight on the bundle over the tube. *)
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
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ReferenceWeight.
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

(** Source for [aer_tube_weight]: blueprint st:curved, eq:st:lambda.
    The Hilbert–Schmidt norm refers to the extension by zero on the
    normal space. *)
Definition aer_tube_weight (z : L) :=
  @aer_reference_weight R n S (pos z) (h (F z)) curved `|(dn (F z) : HN)|.

(** Source for [aer_tube_weight_nonnegative]: blueprint st:curved,
    eq:st:lambda. *)
Lemma aer_tube_weight_nonnegative z : 0 <= aer_tube_weight z.
Proof.
rewrite /aer_tube_weight /aer_reference_weight; case: curved; last exact: lexx.
exact: addr_ge0 (addr_ge0 (sqr_ge0 _) (sqr_ge0 _)) (sqr_ge0 _).
Qed.

Hypotheses (high : @is_euclidean_submanifold R n m 3 S)
  (tensor : @aer_reference_tensor R n m S Xi)
  (dh : @aer_tangential_derivative R n m S h D).

(** Source for [aer_tube_weight_continuous]: blueprint st:measures,
    following eq:st:measures. *)
Theorem aer_tube_weight_continuous :
  continuous (fun z => (aer_tube_weight z : line)).
Proof.
have [P smooth] := (@norm_class_firstP R E E N N GN GN U p).1 (aer_nearest_class_one tube).1.
have cf := @aer_projected_continuous R n m U p P smooth.
have sf z : S (F z) := @aer_tube_range R n m S U k tube (pos z) (set_valP z).
have ch := @aer_mean_field_class R n m S Xi (aer_tube_manifold tube) tensor 1 high.
have c1 := @aer_field_along R n S h ch [the topologicalType of L] F cf sf.
have c2 := @aer_normal_derivative_along R n m S h (aer_tube_manifold tube)
  ch [the topologicalType of L] F cf sf D dh.
have c0 := inner_metric_continuousB (@aer_position_continuous R n m U) cf.
have norm : continuous (fun q : X => (N q : line)) := norm_continuous.
have normH : continuous (fun q : HN => (`|q| : line)) := norm_continuous.
have sq : continuous (fun t : line => (t^+2 : line)).
  change (continuous (fun t : R^o => t^+2)).
  rewrite (funext (fun x : R^o => expr2 x))=> t.
  by apply: cvgM; exact: cvg_id.
have z2 := continuous_function_composition (continuous_function_composition c0 norm) sq.
have h2 := continuous_function_composition (continuous_function_composition c1 norm) sq.
have d2 := continuous_function_composition (continuous_function_composition c2 normH) sq.
change (continuous (fun z : L => (aer_tube_weight z : R^o))).
rewrite /aer_tube_weight /aer_reference_weight; case: curved=> z; last exact (@cvg_cst _ 0 L (nbhs z) _).
change ((fun q : L => (N (pos q-F q))^+2+(N (h (F q)))^+2+`|(dn (F q) : HN)|^+2)
  @ z --> ((N (pos z-F z))^+2+(N (h (F z)))^+2+`|(dn (F z) : HN)|^+2 : R^o)).
exact: cvgD (cvgD (z2 z) (h2 z)) (d2 z).
Qed.
Hypotheses (flat : curved = false -> forall y, S y -> forall u v, Xi y u v = 0)
  (mn : (m <= n)%N).
Local Notation M := ((2:R)^+m).

(** Source for [aer_tube_weight_error]: blueprint lt:jacobian,
    item:lt:jac:formula. Substitute the trace and the normal
    derivative of the mean curvature field. *)
Theorem aer_tube_weight_error (P : E -> H) :
  is_norm_class_one_field N N U p P ->
  forall z : L, `|@image_bundle_jacobian R n m P (inc z) - 1| <=
    M * (1+M*k^+2) * (aer_tube_tilt tube z + aer_tube_weight z).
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
have [_ bounds _] := @aer_tube_jacobian_uniform R n m S U k tube (pos z) uz
  (P (pos z)) d b (h (F z)) form mean mn (inc z).2 curved `|(dn (F z) : HN)| zero.
exact bounds.
Qed.
End ReferenceWeight.
