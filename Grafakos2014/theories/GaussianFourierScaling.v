(** Grafakos (2014), Proposition 2.2.11(8), p. 110, used in
    (2.2.15), p. 112. Apply the Fourier dilation law to the
    normalized Gaussian with the same phase convention. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  Bilinear CircularTrigonometrySealed EuclideanLebesgueDimensions EuclideanPositiveAffineIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP.
From Grafakos2014 Require Import FourierPhase.
From Grafakos2014 Require Import GaussianKernel GaussianFourierProduct.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianFourierScaling.
Variables (R : realType) (n : nat).
Local Notation T := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation I f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Local Notation G := (@grafakos_gaussian R n).
Local Notation C := (@grafakos_fourier_cos R n).
Local Notation S := (@grafakos_fourier_sin R n).
Local Notation angle := (@grafakos_fourier_angle R n).

Theorem grafakos_2_2_11_gaussian_fourier_dilation (r : R) (xi : T) :
  0 < r ->
  I (fun x : T => G (r*:x)*C xi x) ((r^+n)^-1*G (r^-1*:xi)) /\
  I (fun x : T => -G (r*:x)*S xi x) 0.
Proof.
move=> hr.
have hR : r != 0 := lt0r_neq0 hr.
have hRi : 0 < r^-1 by rewrite invr_gt0.
have [hC hS] := @grafakos_2_2_9_gaussian_fourier R n (r^-1*:xi).
have hA x : angle (r^-1*:xi) (r*:x) = angle xi x.
  rewrite /grafakos_fourier_angle (bilZl (@euclidean_inner_bilinear R n))
    (bilZr (@euclidean_inner_bilinear R n)).
  change (2*@CircularTrigonometry.half_period R*
    (r*(r^-1*euclidean_inner_product x xi)) = 2*@CircularTrigonometry.half_period R*euclidean_inner_product x xi).
  have e : r*(r^-1*euclidean_inner_product x xi) = euclidean_inner_product x xi
    by rewrite mulrA (mulfV hR) mul1r.
  by rewrite e.
have hA' x : (r^-1)^-1*:(x-(0:T)) = r*:x by rewrite invrK subr0.
have hc := @euclidean_positive_affine_integral R n (0:T) r^-1 _ _ hRi hC.
have hs := @euclidean_positive_affine_integral R n (0:T) r^-1 _ _ hRi hS.
have ePow : ((r^-1)^+n) = (r^+n)^-1 by rewrite -exprVn.
split.
- rewrite ePow in hc.
  apply: (measure_integral_graph_equivalent _ hc)=> x z.
  by rewrite !real_total_integrand_graph hA' /grafakos_fourier_cos hA.
rewrite mulr0 in hs.
apply: (measure_integral_graph_equivalent _ hs)=> x z.
by rewrite !real_total_integrand_graph hA' /grafakos_fourier_sin hA.
Qed.
End GaussianFourierScaling.
