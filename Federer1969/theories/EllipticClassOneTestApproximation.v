(** Federer (1969), 5.2.3, p. 536: regularize a compactly
    supported class-one test inside the original open domain.
    The smooth tests have a single compact support bound, and
    their values and actual gradients converge uniformly. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormRegularityLocal NormDifferentialLocal
  NormBoundedLinearTopology GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  EuclideanHomInnerCharts EuclideanHomCompositionBound EuclideanHomOperator
  EuclideanDistributionMeasureContext EuclideanOwnNormCompleteness
  SmoothCompactSet SmoothCompactInteriorThickening
  CurrentClassOneCompactPlateau CurrentMapDifferential CurrentMapDifferentialOpenRestriction
  NormLocalLipschitzScalarProduct EuclideanLocalLipschitzCompactSupport
  SmoothingKernelSealed SmoothingDilationSealed SmoothingDilationSmooth
  SmoothingDilationNonzeroRadius SmoothingConvolutionUP ContinuousCompactConvolution
  ContinuousSmoothingSmoothness SmoothingLipschitzError CompactSmoothingSupport
  ClassOneSmoothingDifferentialUniform GeometricUniformTail
  EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TestApproximation.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation Op := (@euclidean_operator_norm R m k).
Variable U : set X.
Variable theta : X -> Y.
Variable K : smooth_compact_set GX U.
Hypothesis htheta : norm_class GX GY U theta 1%N.
Hypothesis hOff : forall x, ~ smooth_compact_carrier K x -> theta x = 0.
Local Notation D := (@current_map_differential R m k U).
Local Notation D0 := (@current_map_differential R m k setT).

(** Source for [elliptic_class_one_test_approximation]: the
    regularization in Federer 5.2.3, p. 536, using the common
    compact support in 4.1.2, p. 348, and the corresponding
    class-one limit of 4.1.14, p. 372. *)
Theorem elliptic_class_one_test_approximation :
  exists (C : smooth_compact_set GX U) (g : nat -> X -> Y),
    smooth_compact_carrier K `<=` smooth_compact_carrier C /\
    (forall i, is_elliptic_system_test U (g i)) /\
    (forall i x, ~ smooth_compact_carrier C x -> g i x = 0) /\
    (forall eps : R, 0 < eps -> exists N : nat, forall i, (N <= i)%N ->
      forall x, smooth_compact_carrier C x ->
        NY (g i x - theta x) < eps /\ NH (D (g i) x - D theta x) < eps).
Proof.
have hCont := norm_class_continuous htheta.
have hU x (hx : U x) : norm_domain_interior NX U x := (hCont x hx).1.
have hKClosed : @closed NT (smooth_compact_carrier K) :=
  compact_closed (@metric_hausdorff R NT) (smooth_compact_is_compact K).
have htheta0 : norm_class GX GY setT theta 1%N.
  apply: norm_class_local_representatives=> x _.
  case: (pselect (U x))=> hx.
  - exists U, theta; split; first exact: hx.
    split; first by [].
    split; first exact: htheta.
    by [].
  - pose O := (~` smooth_compact_carrier K)%classic.
    have hOpen : @open NT O := closed_openC hKClosed.
    have hInterior y (hy : O y) : norm_domain_interior NX O y.
      exact: (norm_domain_interior_neighbourhood GX O y).2
        (open_nbhs_nbhs (conj hOpen hy)).
    exists O, (fun _ : X => (0 : Y)); split.
    + move=> hxK; exact: hx (smooth_compact_in_domain K x hxK).
    + split; first by [].
      split; first exact: norm_class_constant hInterior.
      by move=> y hy; rewrite hOff.
have hthetaOne := (@norm_class_firstP R X Y NX NY GX GY setT theta).1 htheta0.
have hthetaCont := norm_class_continuous htheta0.
have hLip := @norm_class_one_locally_metric_lipschitz R X Y NX NY GX GY setT theta hthetaOne.
have [L [hL hBound]] := @euclidean_local_lipschitz_compact_support_global R m Y NY GY
  theta (smooth_compact_carrier K) (smooth_compact_is_compact K) hOff hLip.
have [r [hr [C [hKC hTube]]]] :=
  @smooth_compact_interior_thickening R X NX GX m (@coordinate_basis R m)
    (@coordinate_basisP R m) U hU K.
pose phi := @SmoothingKernel.value R m.
pose hPhi := @SmoothingKernel.laws R m.
pose family := @SmoothingDilation.value R m phi.
pose hFamily := @SmoothingDilation.laws R m phi.
have hExists (e : R) : exists ge : X -> Y, 0 < e ->
  is_smoothing_convolution GY (family e) theta ge.
  case: (pselect (0 < e))=> he; last by exists (fun _=>0); move=> /he.
  have [ge hge] := @continuous_compact_convolution_exists R m Y NY GY
    (@euclidean_own_norm_complete R k) theta hthetaCont (family e)
    (@smoothing_dilation_smooth R m phi hPhi family hFamily e he) e
    (@smoothing_dilation_zero_beyond_radius R m phi family hPhi hFamily e he).
  by exists ge.
have [G hG] := choice hExists.
have hSmooth e (he : 0 < e) := @continuous_smooth_convolution_smooth R m Y NY GY
  (@euclidean_own_norm_complete R k) theta hthetaCont (family e) e (G e)
  (@smoothing_dilation_smooth R m phi hPhi family hFamily e he)
  (@smoothing_dilation_zero_beyond_radius R m phi family hPhi hFamily e he) (hG e he).
pose q : R := 1 / 2.
have hq : 0 < q < 1 by rewrite /q; apply/andP; split; lra.
pose e i := r * q ^+ i.
have he i : 0 < e i := mulr_gt0 hr (exprn_gt0 i (andP hq).1).
have hSmall i : e i <= r.
  have hPow : q ^+ i <= 1 := exprn_ile1 i (ltW (andP hq).1) (ltW (andP hq).2).
  have hScale : r * q ^+ i <= r * 1 := ler_wpM2l (ltW hr) hPow.
  by rewrite mulr1 in hScale.
pose g i := G (e i).
have hGOff i := @compact_smoothing_support_bound R m Y NY GY phi hPhi family hFamily
  (smooth_compact_carrier K) (smooth_compact_carrier C) r (e i) theta (g i)
  hTube (he i) (hSmall i) hOff (hG (e i) (he i)).
exists C,g; split; first exact: hKC.
split.
- move=> i; split.
  + move=> j; exact: (@norm_class_open_restriction R X Y NX NY GX GY
      setT U (g i) j (fun _ _=>Logic.I) hU (hSmooth (e i) (he i) j)).
  + exists (smooth_compact_carrier C); split.
    * have h := continuous_compact
        (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m))
        (smooth_compact_is_compact C).
      change (@compact T ((fun x : X => x) @` smooth_compact_carrier C)) in h.
      by rewrite image_id in h.
    * split; first exact: smooth_compact_in_domain.
      exact: hGOff.
split; first exact: hGOff.
move=> eps hEps.
pose M : R := Num.sqrt (m%:R : R) + 1.
have hM : 0 < M by rewrite /M; have := sqrtr_ge0 (m%:R:R); lra.
have hEta : 0 < eps / M by rewrite divr_gt0.
pose C0 := @Build_smooth_compact_set R X NX GX setT
  (smooth_compact_carrier C) (fun _ _=>Logic.I) (smooth_compact_is_compact C).
have [d [hd hDiff]] := @class_one_smoothing_differential_uniform R m k
  phi hPhi family hFamily theta G hG hthetaOne C0 (eps / M) hEta.
have [Nv hNv] := @geometric_uniform_tail R q (L*r) eps hq
  (mulr_ge0 (ltW hL) (ltW hr)) hEps.
have [Nd hNd] := @geometric_uniform_tail R q r d hq (ltW hr) hd.
exists (maxn Nv Nd)=> i hi x hx.
have hVI : (Nv <= i)%N := leq_trans (leq_maxl Nv Nd) hi.
have hDI : (Nd <= i)%N := leq_trans (leq_maxr Nv Nd) hi.
split.
- have hErr := @smoothing_lipschitz_error_bound R m Y NY GY
    (@euclidean_own_norm_complete R k) phi hPhi family hFamily (e i) theta (g i) L
    (he i) (ltW hL) (hG (e i) (he i)) hBound x.
  have hScale : L * e i = q ^+ i * (L * r) by rewrite /e; ring.
  rewrite hScale in hErr; exact: le_lt_trans hErr (hNv i hVI).
have hRad : e i < d by rewrite /e mulrC; exact: hNd i hDI.
have hOp := hDiff (e i) (he i) hRad x hx.
have hxU := smooth_compact_in_domain C x hx.
rewrite (@current_map_differential_open_restriction R m k U setT hU (fun _ _=>Logic.I)
  (g i) (hSmooth (e i) (he i)) x hxU).
have hDtheta : D theta x = D0 theta x.
  apply: current_map_differential_unique.
  apply: (@norm_differential_restrict R X Y NX NY setT U theta x (D0 theta x)
    (fun _ _=>Logic.I) (hU x hxU)).
  exact: (@current_class_one_map_differential_actual R m k setT theta hthetaOne x Logic.I).
rewrite hDtheta.
apply: le_lt_trans (euclidean_hilbert_le_dimension_operator_norm (D0 (g i) x - D0 theta x)) _.
have hOp0 := real_seminorm_nonnegative (@euclidean_operator_norm_is_norm R m k).1
  (D0 (g i) x - D0 theta x).
have hUpper : Num.sqrt m%:R * Op (D0 (g i) x - D0 theta x) <=
    M * Op (D0 (g i) x - D0 theta x).
  have hCM : Num.sqrt m%:R <= M by rewrite /M lerDl; exact: ler01.
  exact: (ler_wpM2r hOp0 hCM).
apply: le_lt_trans hUpper _.
have hTop : M * (eps / M) = eps by rewrite mulrC divfK // gt_eqF.
have hScale : M * Op (D0 (g i) x - D0 theta x) < M * (eps / M).
  by rewrite (ltr_pM2l hM); exact: hOp.
by rewrite hTop in hScale.
Qed.
End TestApproximation.
