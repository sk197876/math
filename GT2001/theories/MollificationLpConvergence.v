(** Gilbarg and Trudinger (2001), Lemma 7.2, pp. 148–149.
    The whole-space approximation follows from the printed
    decomposition through a compact continuous approximant. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions
  EuclideanLebesgueCompactInner EuclideanRadonNormPresentation
  SmoothingKernelUP SmoothingDilationUP SmoothingConvolutionUP SmoothingConvolutionArithmetic
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP.
From GT2001 Require Import MollificationLpRegularization MollificationCompactConvergence.
From GT2001 Require Import MollificationContinuousDensity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Convergence.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation E := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Variables (phi : X -> R) (psi : R -> X -> R).
Hypotheses (hPhi : is_smoothing_kernel phi) (hPsi : is_smoothing_dilation phi psi).
Variable p : R.
Hypothesis hp : 1 < p.
Local Notation L := (total_scalar_lp Leb p%:E).
Local Notation N := (finite_total_scalar_lp_norm Leb p%:E).
Local Notation C h f g := (is_smoothing_convolution GS (psi h) f g).
Local Notation diff f g := (fun x : X => f x-g x).

Lemma gt_7_13_smoothing_family_lp (f : X -> R) :
  L f -> exists g : R -> X -> R, forall h, 0 < h -> C h f (g h) /\ L (g h) /\ N (g h) <= N f.
Proof.
move=> hf.
have hExists h : exists g : X -> R, 0 < h -> C h f g /\ L g /\ N g <= N f.
  case: (pselect (0<h))=> hh; last by exists (fun _ => 0); move=> hBad; exfalso; exact: hh hBad.
  have [g [hg [_ [hG hBound]]]] := @gt_7_13_smooth_lp_regularisation R n p phi psi hPhi hPsi f h hp hh hf.
  by exists g.
have [g hG] := choice hExists.
by exists g.
Qed.

Theorem gt_7_2_mollification_lp_converges (f : X -> R) (g : R -> X -> R) :
  L f -> (forall h, 0 < h -> C h f (g h)) ->
  forall epsilon, 0 < epsilon -> exists delta, 0 < delta /\ forall h, 0 < h -> h < delta ->
  L (g h) /\ N (diff (g h) f) < epsilon.
Proof.
move=> hf hg epsilon he.
have hSmall : 0 < epsilon/3 by rewrite divr_gt0 ?ltr0n.
have hRadon := @euclidean_radon_norm_presentation R n Leb hm (@euclidean_lebesgue_radon R n).
have [w [hW [hWL hNear]]] := @gt_7_2_compact_continuous_dense R E Leb hm hRadon p
  f (epsilon/3) (ltW hp) hSmall hf.
have [v hv] := gt_7_13_smoothing_family_lp hWL.
have [delta [hDelta hMiddle]] := @gt_7_1_compact_continuous_mollification_lp R n phi psi hPhi hPsi p
  w v (ltW hp) hW hWL (fun h hh => conj (hv h hh).1 (hv h hh).2.1) (epsilon/3) hSmall.
exists delta; split=> // h hh hdh.
have [g0 [h0 [_ [hG _]]]] := @gt_7_13_smooth_lp_regularisation R n p phi psi hPhi hPsi f h hp hh hf.
have eG : g0=g h := @smoothing_convolution_unique R n R^o NS GS (psi h) f g0 (g h) h0 (hg h hh).
rewrite eG in hG; split=> //.
have hSub f0 f1 : L f0 -> L f1 -> L (diff f0 f1) :=
  @total_scalar_lp_subtract R T Leb hm p%:E f0 f1.
have hFW := hSub _ _ hf hWL.
have hWF := hSub _ _ hWL hf.
have hGW := hSub _ _ hG (hv h hh).2.1.
have hMiddleLp := hSub _ _ (hv h hh).2.1 hWL.
have hDiff := @smoothing_convolution_subtract R n R^o NS GS (psi h) f w (g h) (v h)
  (hg h hh) (hv h hh).1.
have [u [hu [_ [_ hContract]]]] :=
  @gt_7_13_smooth_lp_regularisation R n p phi psi hPhi hPsi (diff f w) h hp hh hFW.
have eU := @smoothing_convolution_unique R n R^o NS GS (psi h) (diff f w) u _ hu hDiff.
rewrite eU in hContract.
have eNorm : N (diff f w) = N (diff w f).
  have e : diff f w = (fun x => (-1)*(w x-f x)) by apply: funext=> x; rewrite mulN1r opprB.
  by rewrite e (function_seminorm_scale (finite_total_scalar_lp_norm_laws hm p%:E) _ hWF)
    normrN normr1 mul1r.
rewrite eNorm in hContract.
have hTriangle f0 f1 : L f0 -> L f1 ->
    N (fun x => f0 x+f1 x) <= N f0+N f1 :=
  @function_seminorm_triangle _ _ _ _ (finite_total_scalar_lp_norm_laws hm p%:E) f0 f1.
pose b x := (g h x-v h x)+(v h x-w x).
have hBL := @total_scalar_lp_add R T Leb hm p%:E _ _ hGW hMiddleLp.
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
End Convergence.
