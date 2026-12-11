(** Gilbarg and Trudinger (2001), Lemmas 7.1 and 7.2, pp. 148–149.
    On a compact continuous input, uniform regularisation on a
    common compact support implies convergence in the Lebesgue norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm FiniteCoordinates
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormClassZeroWhole
  RealMetricBackground ScalarNormMetricCompleteness LocalUniquenessExample
  EuclideanLebesgueDimensions EuclideanCompactLebesgueData
  MeasureUP MeasureBasic SmoothCompactSet SmoothCompactInteriorThickening
  CompactSupportFunctionUP CompactSmoothingSupport ContinuousSmoothingLocallyUniform
  SmoothingKernelUP SmoothingDilationUP SmoothingConvolutionUP
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpFiniteSeminorm RealPower.
From GT2001 Require Import MollificationUniformLp.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactConvergence.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation E := (real_norm_metric_space GX).
Local Notation M := (real_line_metric R).
Local Notation S := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Variables (phi : X -> R) (psi : R -> X -> R).
Hypotheses (hPhi : is_smoothing_kernel phi) (hPsi : is_smoothing_dilation phi psi).
Variable p : R.
Local Notation L := (total_scalar_lp Leb p%:E).
Local Notation N := (finite_total_scalar_lp_norm Leb p%:E).

Theorem gt_7_1_compact_continuous_mollification_lp (f : E -> R) (g : R -> X -> R) :
  1 <= p -> @compactly_supported_continuous_functions R E f -> L f ->
  (forall h, 0 < h -> is_smoothing_convolution GS (psi h) f (g h) /\ L (g h)) ->
  forall epsilon, 0 < epsilon -> exists delta, 0 < delta /\ forall h, 0 < h -> h < delta ->
    N (fun x : T => g h x-f x) < epsilon.
Proof.
move=> hp [hf hCompact] hLp hg epsilon hEpsilon.
pose C := @real_function_support R E f.
pose K := @Build_smooth_compact_set R X NX GX setT C (fun _ _ => Logic.I) hCompact.
have hOff x : ~ C x -> f x=0 := @real_function_zero_off_support R E f x.
have hC0 := @norm_continuous_whole_class_zero R X R^o NX NS GX GS f.
have hClass : NormClassOneUP.norm_class_zero NX NS setT f.
  apply: hC0=> x.
  exact (@continuous_comp E M S (fun x : E => (f x : M)) (fun v : M => (v : S))
    x (hf x) (@scalar_line_to_norm_continuous R (f x))).
have [r [hr [D [hKD hThick]]]] := @smooth_compact_interior_thickening
  R X NX GX n (@coordinate_basis R n) (@coordinate_basisP R n) setT
  (fun x _ => norm_full_domain_interior NX x) K.
pose A := (smooth_compact_carrier D : set T).
pose m := fine (Leb A).
have hM0 : 0 <= m := fine_ge0 (measure_nonnegative hm A).
have hAM := @euclidean_smooth_compact_lebesgue_measurable R n setT D.
have hAF : Leb A \is a fin_num.
  rewrite ge0_fin_numE; last exact: measure_nonnegative hm A.
  exact: (@euclidean_smooth_compact_lebesgue_finite R n setT D).
have hMass : Leb A = m%:E by rewrite /m fineK.
pose B := real_power m p^-1.
have hB : 0 <= B := real_power_nonnegative _ _.
pose e := epsilon/(B+1).
have hB1 : 0 < B+1 := ltr_wpDl hB ltr01.
have he : 0 < e by rewrite /e divr_gt0.
have [delta [hDelta hApprox]] := @continuous_smoothing_locally_uniform R n R^o NS GS
  (@scalar_norm_metric_complete R) phi hPhi psi hPsi f g (fun h hh => (hg h hh).1)
  hClass D e he.
exists (Num.min r delta); split; first by rewrite lt_min hr hDelta.
move=> h hh; rewrite lt_min=> /andP [hrh hdh].
have hOffG := @compact_smoothing_support_bound R n R^o NS GS phi hPhi psi hPsi
  C A r h f (g h) hThick hh (ltW hrh) hOff (hg h hh).1.
pose error x := g h x-f x.
have hError := @total_scalar_lp_subtract R T Leb hm p%:E _ _ (hg h hh).2 hLp.
have hErrOff x : ~ A x -> error x=0.
  move=> hx.
  have hCx : ~ C x by move=> hC; exact: hx (hKD x hC).
  by rewrite /error (hOffG x hx) (hOff x hCx) subrr.
have [hErr hEst] := @gt_7_1_finite_support_norm_bound R T Leb hm p
  error A m e hp hM0 (ltW he) hAM hMass hError.2.1
  (fun x hx => ltW (hApprox h hh hdh x hx)) hErrOff.
apply: le_lt_trans hEst _.
rewrite /e mulrAC ltr_pdivrMr //.
by rewrite (ltr_pM2l hEpsilon) ltrDl.
Qed.
End CompactConvergence.
