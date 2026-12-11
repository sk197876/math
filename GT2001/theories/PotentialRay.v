(** Gilbarg and Trudinger (2001), Lemma 7.14, p. 161.
    Integrate the directional derivative of a compactly supported
    test along a ray before averaging over the unit sphere. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormClassOneUP NormDifferentialUP
  NormHigherCurveDerivativeUP NormDifferentialAffineLine
  NormClassOneDirectionalField RealClassOneSegmentIntegral
  LebesgueScalarMeasure MeasureSubsetIntegral SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [gt_7_14_ray_integral]: the first display in the
    proof of Lemma 7.14, p. 161, for a ray truncated at an
    endpoint beyond the support of the function. *)
Theorem gt_7_14_ray_integral (R : realType) n (u : R_n R n -> R)
    (Du : R_n R n -> Hom (R_n R n) R^o) (x w : R_n R n) (r : R) :
  is_norm_class_one_field (inner_norm (@euclidean_inner_productP R n))
    (fun s : R^o => `|s|) setT u Du ->
  0 <= r -> u (x+r*:w) = 0 ->
  is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,r]
    (real_total_integrand (fun t => Du (x+t*:w) w)) (-u x)%:E.
Proof.
move=> hU hr hEnd.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose hR := @scalar_absolute_value_norm R.
pose F t := u (x+t*:w).
pose d t := Du (x+t*:w) w.
have hD := @norm_class_one_directional_continuous R (R_n R n) R^o
  NX (fun s : R^o => `|s|) hX hR setT u Du w hU.
have hC := @norm_class_zero_along_affine_line R (R_n R n) R^o NX
  (fun s : R^o => `|s|) hX setT (fun y => Du y w) x w hD.
have hDiff t := @norm_differential_along_affine_line R (R_n R n) R^o NX
  (fun s : R^o => `|s|) hX hR setT u x w t (Du (x+t*:w))
  (@norm_class_one_differential R (R_n R n) R^o NX (fun s : R^o => `|s|)
    setT u Du hU (x+t*:w) Logic.I).
have e t : hom_comp (Du (x+t*:w)) (scalar_coefficient_linear_map w) =
    scalar_coefficient_linear_map (d t).
  apply: hom_ext=> s.
  change (Du (x+t*:w) (s*:w) = s *: (Du (x+t*:w) w)).
  by rewrite linearZ.
have hAlong t : has_norm_differential (fun s : R^o => `|s|) (fun s : R^o => `|s|)
    setT F t (scalar_coefficient_linear_map (d t)).
  by rewrite -e; exact: hDiff.
have hSeg := @real_class_one_segment_integral R F d 0 r hr hAlong hC.
by rewrite /F scale0r addr0 hEnd sub0r in hSeg.
Qed.

(** Source for [gt_7_14_polar_weight]: the change of variables
    y = x + r*w in the second display of the proof of Lemma 7.14.
    The radial Jacobian cancels the denominator and the radial
    factor in the numerator on each unit direction. *)
Lemma gt_7_14_polar_weight (R : realType) n (L : Hom (R_n R n) R^o)
    (w : R_n R n) (r : R) :
  (0 < n)%N -> 0 < r ->
  inner_norm (@euclidean_inner_productP R n) w = 1 ->
  r^+n.-1 * (L (- (r*:w)) /
    (inner_norm (@euclidean_inner_productP R n) (r*:w))^+n) = - L w.
Proof.
move=> hn hr hw.
rewrite inner_normZ (ger0_norm (ltW hr)) hw mulr1 linearN linearZ.
change (r^+n.-1 * (-(r*L w) / r^+n) = -L w).
have er : (r^+n = r * r^+n.-1)%R by rewrite -exprS (prednK hn).
have e : r^+n.-1 * (-(r*L w) / r^+n) = -L w * (r^+n.-1*r) / r^+n by ring.
by rewrite e (mulrC (r^+n.-1) r) -er -mulrA mulfV ?expf_neq0 ?gt_eqF // mulr1.
Qed.
