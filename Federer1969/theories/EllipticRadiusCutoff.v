(** Federer (1969), 5.2.3, p. 536: a smooth cutoff equal to
    one on the smaller ball, supported inside the larger ball,
    and with differential bounded strictly by 1/t. *)
From mathcomp Require Import all_boot all_order all_algebra reals classical_sets topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerNormInequalities InnerNormDifferential HilbertFormCompactness RealNormUP NormMetric NormRegularity
  NormClassOneUP NormDifferentialUP NormDifferentialLipschitzBound NormOpenDomainLaws
  ScalarNormMetricCompleteness LocalUniquenessExample IntervalBumpFunctions
  CompactSupportFunctionUP MetricClosedBalls EuclideanNormClosedBalls
  SmoothingKernelSealed SmoothingDilationSealed SmoothingDilationSmooth
  SmoothingDilationNonzeroRadius SmoothingConvolutionExistence
  CompactSmoothConvolutionSmoothness ContinuousFieldLocalIntegrability
  SmoothingLipschitzBound SmoothingPointwiseOscillation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RadiusCutoff.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation GX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation T := (real_norm_metric_space GX).
Variable b : X.
Variables r rho t : R.

(** Source for [elliptic_radius_cutoff_exists]: the cutoff phi in
    Federer 5.2.3, p. 536. The slack 0<t<rho-r allows the
    regularization of 4.1.2 to preserve both plateaux while
    giving a Lipschitz constant strictly smaller than 1/t. *)
Theorem elliptic_radius_cutoff_exists :
  0 < r -> 0 < t -> t < rho - r ->
  exists (phi : X -> R^o) (L : R),
    norm_class_all_orders GX GR setT phi /\
    (forall x, 0 <= phi x <= 1) /\
    (forall x, NX (x - b) <= r -> phi x = 1) /\
    compact (@real_function_support R T phi) /\
    @real_function_support R T phi `<=` [set x | NX (x - b) < rho] /\
    0 <= L /\ L < t^-1 /\
    forall x (D : Hom X R^o),
      has_norm_differential NX (fun a : R^o => `|a|) setT phi x D ->
      forall v, `|D v| <= L * NX v.
Proof.
move=> hr ht htr.
pose e := (rho - r - t) / 8.
pose w := rho - r - 4 * e.
have he : 0 < e by rewrite /e divr_gt0 // subr_gt0.
have hw : t < w by rewrite /w /e; nra.
have hw0 : 0 < w := lt_trans ht hw.
pose L : R := w^-1.
have hL : 0 <= L by rewrite /L invr_ge0; exact: ltW hw0.
have hLt : L < t^-1.
  have hLT : 1 < w / t by rewrite ltr_pdivlMr // mul1r.
  by rewrite /L -(ltr_pM2r hw0) mulVf ?gt_eqF // mulrC.
pose f (x : X) : R^o := Order.max 0 (Order.min 1 ((rho - 2 * e - NX (x - b)) * L)).
have hRange x : 0 <= f x <= 1.
  by rewrite /f le_max lexx /= ge_max ler01 ge_min lexx.
have hOne x : NX (x - b) <= r + 2 * e -> f x = 1.
  move=> hx.
  have hle : 1 <= (rho - 2 * e - NX (x - b)) * L.
    rewrite /L ler_pdivlMr // mul1r /w; lra.
  by rewrite /f minEle hle maxEle ler01.
have hZero x : rho - 2 * e <= NX (x - b) -> f x = 0.
  move=> hx.
  have hle : (rho - 2 * e - NX (x - b)) * L <= 0.
    apply: mulr_le0_ge0; last exact: hL; lra.
  have hlt : ~~ (1 <= (rho - 2 * e - NX (x - b)) * L).
    rewrite -ltNge; lra.
  by rewrite /f minEle (negbTE hlt) maxC maxEle hle.
have hLipschitz x y : `|f x - f y| <= L * NX (x - y).
  rewrite /f; apply: le_trans (max0_lipschitz _ _) _.
  apply: le_trans (min1_lipschitz _ _) _.
  rewrite -mulrBl normrM (ger0_norm hL).
  have hsub : (rho - 2 * e - NX (x - b)) - (rho - 2 * e - NX (y - b)) =
      - (NX (x - b) - NX (y - b)) by ring.
  have hReverse : `|NX (x - b) - NX (y - b)| <= NX (x - y).
    have hh := inner_norm_reverse_triangle (@euclidean_inner_productP R m) (x - b) (y - b).
    by rewrite opprB addrA subrK in hh.
  have hMul := ler_wpM2r hL hReverse.
  rewrite hsub normrN.
  nra.
have hClass0 : norm_class_zero NX (fun a : R^o => `|a|) setT f.
  move=> x _; split; first exact: norm_full_domain_interior.
  move=> epsilon hE.
  have hDen : 0 < L + 1 by lra.
  exists (epsilon / (L + 1)); split; first by rewrite divr_gt0.
  move=> z _ hz.
  have hF := hLipschitz (x + z) x.
  have hSub : x + z - x = z by rewrite (addrC x z) addrK.
  rewrite hSub in hF.
  apply: le_lt_trans hF _.
  rewrite ltr_pdivlMr // in hz.
  have hNorm := inner_norm_nonnegative (@euclidean_inner_productP R m) z.
  nra.
pose kernel := @SmoothingKernel.value R m.
pose family := @SmoothingDilation.value R m kernel.
have hKernel := @SmoothingKernel.laws R m.
have hFamily := @SmoothingDilation.laws R m kernel.
have hComplete := @scalar_norm_metric_complete R.
have hSep := @scalar_norm_separable R.
have hField := @continuous_field_locally_norm_integrable R m R^o _ GR f hClass0.
have [phi hConv] := @smoothing_convolution_exists R m R^o _ GR
  hComplete hSep kernel hKernel family hFamily e he f hField.
have hSmooth := @compact_smooth_convolution_smooth R m R^o _ GR
  hComplete hSep f hField (family e) e phi
  (@smoothing_dilation_smooth R m kernel hKernel family hFamily e he)
  (@smoothing_dilation_zero_beyond_radius R m kernel family hKernel hFamily e he) hConv.
have hPlateau x a := @smoothing_pointwise_plateau R m R^o _ GR
  hComplete kernel hKernel family hFamily e f phi he hConv x a.
have hRadius z := @smoothing_dilation_nonzero_radius R m kernel family hKernel hFamily e he z.
have hBound (x z : X) : NX ((x - z) - b) <= NX (x - b) + NX z.
  have hEq : (x - z) - b = (x - b) + -z by rewrite addrAC.
  have hTriangle := real_seminorm_triangle GX.1 (x-b) (-z).
  rewrite inner_normN in hTriangle.
  by rewrite hEq.
have hBound2 (x z : X) : NX (x - b) <= NX ((x - z) - b) + NX z.
  have hEq : x - b = ((x - z) - b) + z by rewrite (addrAC (x-z) (-b) z) subrK.
  have hTriangle := real_seminorm_triangle GX.1 ((x-z)-b) z.
  by rewrite -hEq in hTriangle.
have hPhiOne x : NX (x - b) <= r -> phi x = 1.
  move=> hx; apply: hPlateau=> z hz; apply: hOne.
  have h := hRadius z hz; have hB := hBound x z; lra.
pose K := @metric_closed_ball R T b (rho - e).
have hComp := @euclidean_norm_closed_ball_compact R m b (rho - e).
have hClosed : closed K := compact_closed (@metric_hausdorff R T) hComp.
have hOff x : ~ K x -> phi x = 0.
  move=> hx; apply: hPlateau=> z hz; apply: hZero.
  have hX : rho - e < NX (x - b).
    rewrite ltNge; apply/negP=> hLe; apply: hx.
    change (is_true (NX (b - x) <= rho - e)).
    by rewrite -opprB inner_normN.
  have h := hRadius z hz; have hB := hBound2 x z; lra.
exists phi, L; split; first exact: hSmooth.
split; first exact: (@smoothing_scalar_unit_range R m kernel hKernel family hFamily e f phi he hConv hRange).
split; first exact: hPhiOne.
split; first exact: real_function_compact_support_in_closed_set hComp hClosed hOff.
split.
- move=> x hx.
  have hKx := real_function_support_in_closed_set hClosed hOff hx.
  change (is_true (NX (b - x) <= rho - e)) in hKx.
  rewrite -opprB inner_normN in hKx.
  change (is_true (NX (x - b) < rho)); lra.
split=> //; split=> // x D hD.
apply: (@norm_differential_global_lipschitz_bound R X R^o NX _ GX GR phi x D L hD).
exact: (@smoothing_lipschitz_bound R m R^o _ GR kernel hKernel family hFamily e f phi L he hConv hLipschitz).
Qed.
End RadiusCutoff.
