(** Gilbarg and Trudinger (2001), Lemma 7.14, p. 161, (7.36).
    The signed order-one potential of the gradient gives every
    value of a smooth compactly supported scalar test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric EuclideanLebesgueDimensions EuclideanBallVolume HilbertFormCompactness
  RealNormUP LocalUniquenessExample NormClassOneUP Hom SmoothCompactSet
  MeasureIntegralUP SummableRealFunctionUP.
From GT2001 Require Import PotentialFubiniBounds.
From GT2001 Require Import PotentialCompactDerivative PotentialRadialMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothCompactPotential.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Variable K : smooth_compact_set GX setT.
Variable u : X -> R^o.
Variable D : X -> Hom X R^o.
Hypotheses (hD : is_norm_class_one_field NX NS setT u D)
  (hU0 : forall x, ~ smooth_compact_carrier K x -> u x = 0).

Theorem gt_7_14_smooth_compact_potential x :
  (0 < n)%N ->
  is_measure_integral Leb
    (real_total_integrand (fun z : T => D (x+z) (-z)/(NX z)^+n))
    ((n%:R * euclidean_unit_ball_volume R n) * u x)%R%:E.
Proof.
move=> hn.
have [r [hr [hEnd hOff]]] := @gt_7_14_long_ray_cutoff R n K u D hD hU0 x.
have [M [hM hBound]] := @gt_7_14_compact_derivative_bound R n K u D hD hU0.
apply: (@gt_7_14_potential_formula_of_measurability R n u D x r M
  hn hr hD hEnd hM (fun z v _ => hBound (x+z) v) hOff).
- exact: (@gt_7_14_signed_kernel_measurable R n u D hD x hn).
- move=> t _; exact: (@gt_7_14_ray_section_measurable R n r u D hD x t).
exact: (@gt_7_14_ray_product_measurable R n r u D hD x).
Qed.
End SmoothCompactPotential.
