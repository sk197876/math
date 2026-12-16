(** Kolasiński, Corollary 9.4. Apply Kolasiński–Menne 7.5(2) to
    the distance from the zero multiple point and to the scalar
    components of the average. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear InnerProductUP GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness InnerMetric OrthonormalFamilies RealNormUP RealMetricBackground
  EuclideanApproximateContext LocalZeroDensity PartialFunctionUP
  ApproximateDifferentialUP ApproximateDifferentialRemainder.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints AffineMetricSlope ApproximateAffineUniqueness.
From Menne2012 Require Import MultiplePointAverage.
From KolasinskiMenne2017 Require Import ScalarCompositionApproximateDifferential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDerivativeTilt.
Variables (R : realType) (k l Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Local Notation G := (@menne_matching_distance R (X l) Q).
Local Notation average := (@menne_multiple_point_average R l Q).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation coordinate e := (inner_coordinate (IP l) e).
Variables (A : set (X k)) (f : X k -> MP) (a : E k).
Variables (b : 'I_Q -> E l) (F : 'I_Q -> Hom (E k) (E l)).
Local Notation model := (menne_affine_multiple_point b F).
Local Notation slope := (fine (menne_affine_metric_slope b F (0:E k))).
Local Notation h := (fun x : E k => G (f x) (menne_repeated_point Q (0:X l))).
Local Notation g := (fun x : E k => average (f x)).

Lemma mk2_9_4_component_approximate_differential (e : E l) (D : Hom (E k) (E l)) :
  N l e = 1 -> has_approximate_differential (N l) A g a D ->
  has_approximate_differential abs A (fun x => coordinate e (g x)) a
    (hom_comp (hom_of_linear (coordinate e)) D).
Proof.
move=> unit_g diff.
split; first exact diff.1.
move=> U U0.
have [r r0 small_U] := (metricType_numDomainType.nbhs_mdistP (0:real_line_metric R) U).1 U0.
have density := @approximate_remainder_exceptional_density R k (E l) (N l) (inner_norm_real_norm (IP l))
  A g a D r diff r0.
apply: (local_zero_density_mono (euclidean_approximate_context R k) openT (I : setT a) _ density).
move=> x _ missing [Ax [xa close]].
apply: missing.
pose remainder := g x-g a-D (x-a).
have remainder_E : coordinate e (g x)-coordinate e (g a)-
    hom_comp (hom_of_linear (coordinate e)) D (x-a) = coordinate e remainder.
  by rewrite /remainder hom_compE hom_of_linearE !linearB.
have size : `|coordinate e remainder| <= N l remainder.
  rewrite inner_coordinateE.
  by move: (inner_cauchy (IP l) remainder e); rewrite unit_g mulr1.
have size0 : 0 < N k (x-a) by rewrite inner_norm_gt0 subr_eq0.
pose value := `|coordinate e remainder| / N k (x-a).
exists (value : real_line_metric R); split.
- apply: (@approximate_remainder_quotient_graph R k R^o abs A
    (fun z => coordinate e (g z)) a (hom_comp (hom_of_linear (coordinate e)) D) x value).2.
  by split=> //; split=> //; rewrite remainder_E.
apply: small_U.
change (is_true (`|(0:R)-value| < r)).
rewrite sub0r normrN /value ger0_norm.
- by rewrite ltr_pdivrMr //; exact: le_lt_trans size close.
by rewrite divr_ge0 ?normr_ge0 ?ltW.
Qed.

(** The barycentre part of 9.4 is used independently in 9.17. *)
Theorem mk2_9_4_comparison_barycentre_derivative_bound (Dg : Hom (E k) (E l)) :
  (0 < k)%N -> (0 < Q)%N -> menne_approximate_affine_model A f a model -> f a = model 0 ->
  has_approximate_differential (N l) A g a Dg ->
  forall v, N l (Dg v) <= ((Num.sqrt (Q%:R : R))^-1*slope)*N k v.
Proof.
move=> k0 Q0 affine base diff_g v.
have /andP [slope_nonnegative _] := menne_affine_metric_slope_hilbert_upper b F (0:E k).
have slope0 : 0 <= slope := fine_ge0 slope_nonnegative.
have coefficient0 : 0 <= (Num.sqrt (Q%:R : R))^-1 by rewrite invr_ge0 sqrtr_ge0.
case: (eqVneq (Dg v) 0)=> [->|nonzero].
- rewrite inner_norm0.
  exact: mulr_ge0 (mulr_ge0 coefficient0 slope0) (inner_norm_nonnegative (IP k) v).
pose d := Dg v.
have d0 : 0 < N l d by rewrite inner_norm_gt0.
pose e := (N l d)^-1 *: d.
have unit_e : N l e = 1.
  by rewrite /e inner_normZ ger0_norm ?invr_ge0 ?ltW // mulVf ?gt_eqF.
have lip_g S T : `|coordinate e (average S)-coordinate e (average T)| <=
    (Num.sqrt (Q%:R : R))^-1*G S T.
  rewrite -linearB inner_coordinateE.
  have size := inner_cauchy (IP l) (average S-average T) e.
  rewrite unit_e mulr1 in size.
  exact: le_trans size (menne_multiple_point_average_lipschitz Q0 S T).
have bound := @kolasinski_menne_7_5_2_scalar_approximate_differential R k l Q A f a
  (fun S => coordinate e (average S)) _ b F _ k0 Q0 coefficient0 lip_g affine base
  (mk2_9_4_component_approximate_differential unit_e diff_g) v.
have evaluation : coordinate e d = N l d.
  rewrite inner_coordinateE /e (bilZr (inner_bilinear (IP l))).
  change ((N l d)^-1*euclidean_inner_product d d = N l d).
  by rewrite -(@inner_norm_sqr R (E l) _ (IP l) d) expr2 mulrA mulVf ?gt_eqF // mul1r.
rewrite hom_compE hom_of_linearE -/d evaluation (ger0_norm (ltW d0)) in bound.
exact bound.
Qed.

Theorem mk2_9_4_comparison_derivative_bounds (Dg : Hom (E k) (E l)) (Dh : Hom (E k) R^o) :
  (0 < k)%N -> (0 < Q)%N -> menne_approximate_affine_model A f a model -> f a = model 0 ->
  has_approximate_differential (N l) A g a Dg -> has_approximate_differential abs A h a Dh ->
  forall v, N l (Dg v) <= ((Num.sqrt (Q%:R : R))^-1*slope)*N k v /\
    `|Dh v| <= slope*N k v.
Proof.
move=> k0 Q0 affine base diff_g diff_h v.
split; first exact: (mk2_9_4_comparison_barycentre_derivative_bound k0 Q0 affine base diff_g v).
have lip_h S T (Z : MP) : `|G S Z-G T Z| <= 1*G S T.
  rewrite mul1r ler_norml; apply/andP; split.
  - rewrite lerNl opprB lerBlDr.
    by move: (menne_matching_distance_triangle T S Z); rewrite [G T S]menne_matching_distance_sym.
  by rewrite lerBlDr; exact: menne_matching_distance_triangle S T Z.
have h_bound := @kolasinski_menne_7_5_2_scalar_approximate_differential R k l Q A f a
  (fun S => G S (menne_repeated_point Q (0:X l))) 1 b F Dh k0 Q0 ler01
  (fun S T => lip_h S T _) affine base diff_h v.
by rewrite mul1r in h_bound.
Qed.

End ComparisonDerivativeTilt.
