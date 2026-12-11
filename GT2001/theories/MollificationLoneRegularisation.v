(** Gilbarg and Trudinger (2001), §7.2, pp. 147–149, the regularisation
    (7.13) and Lemma 7.2 for the exponent p = 1 on the whole space.
    The proof is that of MollificationLpRegularization.v and
    MollificationLpConvergence.v: the L1 contraction (7.15) of
    MollificationLoneContraction.v replaces the contraction for p > 1,
    and the approximation by Lemma 7.1 is unchanged. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  EuclideanDistributionMeasureContext RealMetricBackground
  ScalarNormMetricCompleteness LocalUniquenessExample NormClassOneUP
  NormClassZeroTopology NormRegularity BorelFunctionBasic
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner
  EuclideanRadonNormPresentation
  MeasureIntegralUP SummableRealFunctionUP ScalarVectorIntegralIdentification
  GloballySummableFieldLocalIntegrability LocallyIntegrableVectorFieldUP
  SmoothingKernelUP SmoothingDilationUP SmoothingDilationSmooth
  SmoothingDilationNonzeroRadius SmoothingDilationIntegral
  SmoothingConvolutionUP SmoothingConvolutionArithmetic
  CompactScalarKernelBound CompactSmoothConvolutionExistence
  CompactSmoothConvolutionSmoothness TotalScalarLpUP TotalScalarLpClosure
  TotalScalarLpLattice
  TotalScalarLpFiniteSeminorm TotalScalarPairing FunctionLatticeSeminormUP.
From GT2001 Require Import MollificationLoneContraction
  MollificationCompactConvergence MollificationContinuousDensity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LoneRegularisation.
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
Hypotheses (hPhi : is_smoothing_kernel phi)
  (hPsi : is_smoothing_dilation phi psi).
Local Notation L := (total_scalar_lp Leb 1%:E).
Local Notation N := (finite_total_scalar_lp_norm Leb 1%:E).
Local Notation C h f g := (is_smoothing_convolution GS (psi h) f g).
Local Notation diff f g := (fun x : X => f x-g x).

(** Source for [scalar_class_zero_line_continuous]: a scalar function
    of class zero on the whole space is continuous, as required for
    the Borel measurability of u_h in (7.13). *)
Local Lemma scalar_class_zero_line_continuous (f : X -> R) :
  norm_class_zero NX NS setT f -> continuous (fun x : E => (f x : M)).
Proof.
move=> hf x.
exact (@continuous_comp E S M (fun x : E => (f x : S)) (fun v : S => (v : M)) x
  (@norm_class_zero_continuous_at R X R^o NX NS GX GS setT f x hf Logic.I)
  (@scalar_norm_to_line_continuous R (f x))).
Qed.

(** Source for [gt_7_13_lone_locally_integrable]: an integrable
    function is locally integrable, so that its regularisation (7.13)
    is defined, §7.2, p. 147. *)
Lemma gt_7_13_lone_locally_integrable (f : X -> R) :
  L f -> @is_locally_integrable_vector_field R X R^o NX NS GX GS Leb f.
Proof.
move=> hf.
exact: (@globally_summable_field_locally_integrable R n R^o NS GS f (N f)
  hf.2.1 (@total_scalar_lone_absolute_integral R T Leb hm f hf)).
Qed.

(** Source for [gt_7_13_smooth_lone_regularisation]: the
    regularisation (7.13), p. 147, of an integrable function is smooth
    and satisfies (7.15), p. 148, for p = 1. *)
Theorem gt_7_13_smooth_lone_regularisation (f : X -> R) (h : R) :
  0 < h -> L f ->
  exists g : X -> R,
    C h f g /\ norm_class_all_orders GX GS setT g /\ L g /\ N g <= N f.
Proof.
move=> hh hf.
have hField := gt_7_13_lone_locally_integrable hf.
have hKernel := @smoothing_dilation_smooth R n phi hPhi psi hPsi h hh.
have hOff := @smoothing_dilation_zero_beyond_radius R n phi psi hPhi hPsi h hh.
have hC := @scalar_norm_metric_complete R.
have hSep := @scalar_norm_separable R.
have [g hg] := @compact_smooth_convolution_exists R n R^o NS GS hC hSep
  f hField (psi h) hKernel h hOff.
have hSmooth := @compact_smooth_convolution_smooth R n R^o NS GS hC hSep
  f hField (psi h) h g hKernel hOff hg.
have hClass := norm_class_continuous (hKernel 0%N).
have [B [hB0 hBound]] := @compact_scalar_kernel_bound_exists R n (psi h) h
  hClass hOff.
have hK0 := @smoothing_dilation_nonnegative R n phi hPhi psi hPsi h hh.
have hKB z : 0 <= psi h z <= B.
  apply/andP; split; first exact: hK0.
  exact: le_trans (ler_norm _) (hBound z).
have hMass := @smoothing_dilation_integral_one R n phi psi hPhi hPsi h hh.
have hGNC := @scalar_class_zero_line_continuous g
  (norm_class_continuous (hSmooth 0%N)).
have hGC : continuous (fun x : T => (g x : M)).
  move=> x.
  exact (continuous_comp (@euclidean_distribution_inner_to_norm R n x)
    (@hGNC x)).
have hGInt x : is_measure_integral Leb (real_total_integrand
    (fun y : T => psi h (x-y)*f y)) (g x)%:E.
  exact: (@scalar_vector_integral_identification R T Leb _ _ (hg x)).
have [hGL hNorm] := @gt_7_15_euclidean_convolution_lone R n B (psi h)
  f g (scalar_class_zero_line_continuous hClass) hKB hMass hf
  (continuous_borel_function hGC) hGInt.
by exists g.
Qed.

(** Source for [gt_7_13_smoothing_family_lone]: the family of
    regularisations u_h, h > 0, of (7.13) for an integrable u. *)
Lemma gt_7_13_smoothing_family_lone (f : X -> R) :
  L f -> exists g : R -> X -> R,
    forall h, 0 < h -> C h f (g h) /\ L (g h) /\ N (g h) <= N f.
Proof.
move=> hf.
have hExists h : exists g : X -> R, 0 < h -> C h f g /\ L g /\ N g <= N f.
  case: (pselect (0 < h))=> hh; last first.
    by exists (fun _ => 0)=> hBad; exfalso; exact: hh hBad.
  have [g [hg [_ [hG hBound]]]] := gt_7_13_smooth_lone_regularisation hh hf.
  by exists g.
have [g hG] := choice hExists.
by exists g.
Qed.

(** Source for [gt_7_2_mollification_lone_converges]: Lemma 7.2,
    pp. 148–149, for p = 1 on the whole space. The decomposition
    u_h-u = (u-w)_h+(w_h-w)+(w-u) with a compactly supported
    continuous w is the one printed after (7.15). *)
Theorem gt_7_2_mollification_lone_converges (f : X -> R) (g : R -> X -> R) :
  L f -> (forall h, 0 < h -> C h f (g h)) ->
  forall epsilon, 0 < epsilon -> exists delta, 0 < delta /\
    forall h, 0 < h -> h < delta -> L (g h) /\ N (diff (g h) f) < epsilon.
Proof.
move=> hf hg epsilon he.
have hSmall : 0 < epsilon/3 by rewrite divr_gt0 ?ltr0n.
have hRadon := @euclidean_radon_norm_presentation R n Leb hm
  (@euclidean_lebesgue_radon R n).
have [w [hW [hWL hNear]]] := @gt_7_2_compact_continuous_dense R E Leb hm
  hRadon 1 f (epsilon/3) (lexx 1) hSmall hf.
have [v hv] := gt_7_13_smoothing_family_lone hWL.
have [delta [hDelta hMiddle]] := @gt_7_1_compact_continuous_mollification_lp
  R n phi psi hPhi hPsi 1 w v (lexx 1) hW hWL
  (fun h hh => conj (hv h hh).1 (hv h hh).2.1) (epsilon/3) hSmall.
exists delta; split=> // h hh hdh.
have [g0 [h0 [_ [hG _]]]] := gt_7_13_smooth_lone_regularisation hh hf.
have eG : g0 = g h := @smoothing_convolution_unique R n R^o NS GS (psi h)
  f g0 (g h) h0 (hg h hh).
rewrite eG in hG; split=> //.
have hSub f0 f1 : L f0 -> L f1 -> L (diff f0 f1) :=
  @total_scalar_lp_subtract R T Leb hm 1%:E f0 f1.
have hFW := hSub _ _ hf hWL.
have hWF := hSub _ _ hWL hf.
have hGW := hSub _ _ hG (hv h hh).2.1.
have hMiddleLp := hSub _ _ (hv h hh).2.1 hWL.
have hDiff := @smoothing_convolution_subtract R n R^o NS GS (psi h) f w
  (g h) (v h) (hg h hh) (hv h hh).1.
have [u [hu [_ [_ hContract]]]] :=
  gt_7_13_smooth_lone_regularisation hh hFW.
have eU := @smoothing_convolution_unique R n R^o NS GS (psi h) (diff f w)
  u _ hu hDiff.
rewrite eU in hContract.
have eNorm : N (diff f w) = N (diff w f).
  have e : diff f w = (fun x => (-1)*(w x-f x)).
    by apply: funext=> x; rewrite mulN1r opprB.
  by rewrite e (function_seminorm_scale
    (finite_total_scalar_lp_norm_laws hm 1%:E) _ hWF) normrN normr1 mul1r.
rewrite eNorm in hContract.
have hTriangle f0 f1 : L f0 -> L f1 ->
    N (fun x => f0 x+f1 x) <= N f0+N f1 :=
  @function_seminorm_triangle _ _ _ _
    (finite_total_scalar_lp_norm_laws hm 1%:E) f0 f1.
pose b x := (g h x-v h x)+(v h x-w x).
have hBL := @total_scalar_lp_add R T Leb hm 1%:E _ _ hGW hMiddleLp.
have heq : diff (g h) f = (fun x => b x+(w x-f x)).
  by apply: funext=> x; rewrite /b !addrA !subrK.
rewrite heq.
apply: le_lt_trans (hTriangle _ _ hBL hWF) _.
apply: le_lt_trans (lerD (hTriangle _ _ hGW hMiddleLp) (lexx _)) _.
have hFirst := le_lt_trans hContract hNear.
have hMid := hMiddle h hh hdh.
have hSum := ltrD (ltrD hFirst hMid) hNear.
have e3 : epsilon/3+epsilon/3+epsilon/3 = epsilon.
  have e : epsilon/3+epsilon/3+epsilon/3 = epsilon*(3/3) by ring.
  by rewrite e divff ?mulr1.
by rewrite e3 in hSum.
Qed.
End LoneRegularisation.
