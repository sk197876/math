(** Federer (1969), 5.2.3, p. 536: integration by parts
    makes the selected two-by-two gradient minor integrate
    to zero for compactly supported smooth tests. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals classical_sets
  constructive_ereal ring.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormDifferentialScalarProduct
  NormHigherCurveDerivativeUP NormDifferentialDirectional NormRegularity NormRegularityBilinear NormClassOneUP
  SmoothCompactSet InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct FiniteCoordinates EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions CompactScalarDirectionalIntegralZero
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactMinor.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation GX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation NY := (fun t : R^o => `|t|).
Local Notation GY := (@scalar_absolute_value_norm R).
Local Notation C1 := (fun f D => is_norm_class_one_field NX NY setT f D).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable K : smooth_compact_set GX setT.
Variables (f g : X -> R^o) (F G Gv Gw : X -> Hom X R^o).
Variables v w : X.

(** Source for [elliptic_compact_minor_integral_zero]: the
    null-integral identity for p. 536 of Federer 5.2.3.
    The determinant is the difference of two directional
    derivatives of compactly supported scalar products.
    Their integrals vanish by the argument of 4.1.1, p. 346. *)
Theorem elliptic_compact_minor_integral_zero :
  C1 f F -> C1 g G ->
  C1 (fun x => G x v) Gv -> C1 (fun x => G x w) Gw ->
  (forall x, Gv x w = Gw x v) ->
  (forall x, ~ smooth_compact_carrier K x -> f x = 0) ->
  is_measure_integral mu (real_total_integrand
    (fun x => F x v * G x w - F x w * G x v)) (0 : R)%:E.
Proof.
move=> hF hG hGv hGw hMixed hOff.
have hClass h D : C1 h D -> norm_class GX GY setT h 1%N.
  move=> h0; apply: (@norm_class_firstP R X R^o NX NY GX GY setT h).2.
  by exists D.
pose P x := f x * G x w.
pose Q x := f x * G x v.
have hP : norm_class GX GY setT P 1%N :=
  norm_class_scalar_product (hClass _ _ hF) (hClass _ _ hGw).
have hQ : norm_class GX GY setT Q 1%N :=
  norm_class_scalar_product (hClass _ _ hF) (hClass _ _ hGv).
have [DP hDP] := (@norm_class_firstP R X R^o NX NY GX GY setT P).1 hP.
have [DQ hDQ] := (@norm_class_firstP R X R^o NX NY GX GY setT Q).1 hQ.
have hP0 x : ~ smooth_compact_carrier K x -> P x = 0.
  by move=> hx; rewrite /P hOff // mul0r.
have hQ0 x : ~ smooth_compact_carrier K x -> Q x = 0.
  by move=> hx; rewrite /Q hOff // mul0r.
pose hm := euclidean_lebesgue_is_measure R m.
have hzP := @compact_scalar_directional_integral_zero R X NX GX m
  (@coordinate_basis R m) (@coordinate_basisP R m) mu hm
  (@euclidean_distribution_measure_borel R m) (@euclidean_distribution_measure_compact_finite R m)
  (@euclidean_distribution_measure_translation R m) K P DP v hDP hP0.
have hzQ := @compact_scalar_directional_integral_zero R X NX GX m
  (@coordinate_basis R m) (@coordinate_basisP R m) mu hm
  (@euclidean_distribution_measure_borel R m) (@euclidean_distribution_measure_compact_finite R m)
  (@euclidean_distribution_measure_translation R m) K Q DQ w hDQ hQ0.
have hEq : (fun x => DP x v - DQ x w) =
    (fun x => F x v * G x w - F x w * G x v).
  apply: funext=> x.
  have hp := @norm_differential_scalar_product R X R^o NX NY GX GY setT
    f (fun x => G x w) x (F x) (Gw x)
    (norm_class_one_differential hF Logic.I) (norm_class_one_differential hGw Logic.I).
  have hq := @norm_differential_scalar_product R X R^o NX NY GX GY setT
    f (fun x => G x v) x (F x) (Gv x)
    (norm_class_one_differential hF Logic.I) (norm_class_one_differential hGv Logic.I).
  have hpE := norm_differential_unique GX GY (norm_class_one_differential hDP Logic.I) hp.
  have hqE := norm_differential_unique GX GY (norm_class_one_differential hDQ Logic.I) hq.
  rewrite hpE hqE /scalar_vector_product_linear_term !hom_addE !hom_compE !hom_scaleE.
  change (F x v * G x w + f x * Gw x v - (F x w * G x v + f x * Gv x w) = F x v * G x w - F x w * G x v).
  rewrite hMixed; ring.
have hi := real_total_integral_subtract hm hzP hzQ.
by rewrite subrr hEq in hi.
Qed.
End CompactMinor.
