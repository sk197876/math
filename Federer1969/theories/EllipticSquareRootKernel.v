(** Federer (1969), 5.2.3, pp. 534–535: a smooth square root
    of the compact kernel used in the localization inequality. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity
  NormRegularityOperations NormRegularityBilinear GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct InnerNorm HilbertFormCompactness
  CompactSupportFunctionUP SmoothCompactSet SmoothCompactCutoffUP SmoothCompactCutoffSealed
  SmoothCutoffUnitRange NormCompactScalarSummability
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureSubsetIntegral PartialZeroExtensionLaws
  SummableRealFunctionUP SummableRealArithmetic SubsetIntegralArbitraryConstantLower SmoothingKernelUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_square_root_kernel_exists]: choose
    the kernel in Federer 5.2.3, pp. 534–535, as the square of a
    globally smooth function compactly supported in the open
    unit ball. This uses the same cutoff and normalization
    as the existence proof of the kernel in 4.1.2, p. 346. *)
Theorem elliptic_square_root_kernel_exists (R : realType) n :
  exists chi : R_n R n -> R,
    let NX := inner_norm (@euclidean_inner_productP R n) in
    let hNX := inner_norm_real_norm (@euclidean_inner_productP R n) in
    (forall x, 0 <= chi x) /\
    norm_class_all_orders hNX (@scalar_absolute_value_norm R) setT chi /\
    @compact (real_norm_metric_space hNX)
      (@real_function_support R (real_norm_metric_space hNX) chi) /\
    @real_function_support R (real_norm_metric_space hNX) chi `<=`
      [set x | NX x < 1] /\
    is_smoothing_kernel (fun x => chi x ^+ 2).
Proof.
pose X:=R_n R n.
pose hInner:=@euclidean_inner_productP R n.
pose NX:=inner_norm hInner.
pose hNX:=inner_norm_real_norm hInner.
pose mu:=@euclidean_lebesgue_measure R n.
pose hm:=euclidean_lebesgue_is_measure R n.
pose W:= [set x:X|NX (x-0)<1].
have hZeroN:NX (0:X)=0:=real_seminorm_zero hNX.1.
have hZeroW:W 0.
  change (is_true (NX ((0:X)-0)<1)).
  by rewrite subrr hZeroN.
have hInterior x (hx:W x):norm_domain_interior NX W x.
  exact:(@norm_open_ball_domain_interior R X NX hNX 0 1 x hx).
pose A:=@smooth_compact_singleton R X NX hNX W 0 hZeroW.
have hCutoff := @SmoothCompactCutoff.laws R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) W A hInterior.
have [chi [hChi [hRange _]]] := smooth_cutoff_unit_range_exists hCutoff.
have [V [hV [hAV hOne]]]:=smooth_cutoff_neighbourhood_plateau hChi.
have h0V:V 0:=hAV 0 (erefl 0).
pose C:=@Build_smooth_compact_set R X NX hNX (fun _=>True)
  (@real_function_support R (real_norm_metric_space hNX) chi)
  (fun _ _=>Logic.I) (smooth_cutoff_compact hChi).
pose g:=fun x=>chi x*chi x.
have hG:norm_class_all_orders hNX (@scalar_absolute_value_norm R) (fun _=>True) g.
  move=>k; exact:(norm_class_scalar_product (smooth_cutoff_class hChi k) (smooth_cutoff_class hChi k)).
have hOff x:~smooth_compact_carrier C x ->g x=0.
  move=>hx; have h:=@real_function_zero_off_support R (real_norm_metric_space hNX) chi x hx.
  by rewrite /g h mul0r.
have [a hIntegral]:=@norm_compact_scalar_summable R X NX hNX mu hm
  (@euclidean_distribution_measure_borel R n) (@euclidean_distribution_measure_compact_finite R n)
  C g (norm_class_continuous (hG 0%N)) hOff.
have hG0 x:0<=g x by rewrite /g -expr2; exact:sqr_ge0.
have hG1 x:V x ->g x= 1.
  move=>hx; have hOneX:chi x= 1:=hOne x hx.
  by rewrite /g hOneX mul1r.
have hWhole:is_measure_subset_integral mu setT (real_total_integrand g) a%:E.
  apply:(@measure_integral_graph_equivalent R X mu (real_total_integrand g) _ a%:E _ hIntegral).
  move=>x y; symmetry; exact:partial_zero_extension_whole_graph.
have hLower:((1:R)%:E*mu V<=a%:E)%E.
  apply:(@subset_integral_arbitrary_positive_constant_lower R X mu hm V setT
    (real_total_integrand g) a%:E 1 (fun _ _=>Logic.I) ltr01 _ _ hWhole).
  - move=>x _; exists (g x)%:E; split; first by apply/real_total_integrand_graph.
    by rewrite lee_fin; exact:hG0.
  - move=>x y hx hy; move/real_total_integrand_graph:hy=> <-; by rewrite (hG1 x hx).
have hPositive:0<a.
  have hMassPos:=@euclidean_distribution_measure_open_positive R n V 0 hV h0V.
  rewrite mul1e in hLower.
  have h:=lt_le_trans hMassPos hLower.
  by rewrite lte_fin in h.
pose psi x := (Num.sqrt a)^-1 * chi x.
have hPsi : norm_class_all_orders hNX (@scalar_absolute_value_norm R)
    setT psi.
  move=> k; exact: norm_class_scale (smooth_cutoff_class hChi k).
have hClosed : @closed (real_norm_metric_space hNX) (smooth_compact_carrier C) :=
  compact_closed (@metric_hausdorff R (real_norm_metric_space hNX))
    (smooth_compact_is_compact C).
have hPsiOff x : ~ smooth_compact_carrier C x -> psi x = 0.
  move=> hx.
  by rewrite /psi (@real_function_zero_off_support R
    (real_norm_metric_space hNX) chi x hx) mulr0.
have hPsiSupport : @real_function_support R (real_norm_metric_space hNX)
    psi `<=` smooth_compact_carrier C.
  exact: real_function_support_in_closed_set hClosed hPsiOff.
have hPsiCompact : @compact (real_norm_metric_space hNX)
    (@real_function_support R (real_norm_metric_space hNX) psi).
  exact: real_function_compact_support_in_closed_set
    (smooth_compact_is_compact C) hClosed hPsiOff.
have hCUnit x : smooth_compact_carrier C x -> NX x < 1.
  move=> hx.
  have hRadius : W x := smooth_cutoff_support_in_domain hChi hx.
  change (is_true (NX (x - 0) < 1)) in hRadius.
  by rewrite subr0 in hRadius.
exists psi; split.
- move=> x; apply: mulr_ge0 (andP (hRange x)).1.
  by rewrite invr_ge0; exact: sqrtr_ge0.
split; first exact: hPsi.
split; first exact: hPsiCompact.
split; first by move=> x hx; exact: hCUnit (hPsiSupport x hx).
pose phi x := psi x ^+ 2.
change (is_smoothing_kernel phi).
have hPhiE : phi = (fun x => a^-1 * g x).
  apply: funext=> x.
  by rewrite /phi /psi /g exprMn exprVn sqr_sqrtr ?expr2 //; exact: ltW hPositive.
have hPhiOff x : ~ smooth_compact_carrier C x -> phi x = 0.
  by move=> hx; rewrite hPhiE hOff // mulr0.
constructor.
- move=> k; have hE : phi = (fun x => psi x * psi x).
    by apply: funext=> x; rewrite /phi expr2.
  rewrite hE; exact: norm_class_scalar_product (hPsi k) (hPsi k).
- move=> x; exact: sqr_ge0.
- exact: real_function_compact_support_in_closed_set
    (smooth_compact_is_compact C) hClosed hPhiOff.
- move=> x hx; apply: hCUnit.
  by apply: (real_function_support_in_closed_set hClosed hPhiOff).
- have h := @real_total_integral_scale R X mu hm g a a^-1 hIntegral.
  rewrite mulVf in h; last by rewrite gt_eqF.
  by rewrite hPhiE.
Qed.
