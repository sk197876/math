(** Giusti (2003), section 3.3, pp. 88–89. Bound the error of
    the translated regularisation by the translated mollification
    error and the error of translating the original field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealNormUP NormMetric EuclideanLebesgueDimensions
  SmoothingKernelUP SmoothingDilationUP SmoothingConvolutionUP
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpClosure TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From GT2001 Require Import MollificationLpConvergence MollificationLpTranslation.
From Giusti2003 Require Import BoundaryInwardTranslationContinuity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTranslatedMollificationError.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variables (phi : X -> R) (psi : R -> X -> R).
Hypotheses (hPhi : is_smoothing_kernel phi) (hPsi : is_smoothing_dilation phi psi).
Variable p : R.
Hypothesis hp : 1 < p.
Local Notation L := (total_scalar_lp Leb p%:E).
Local Notation N := (finite_total_scalar_lp_norm Leb p%:E).
Local Notation C h f g := (is_smoothing_convolution GS (psi h) f g).
Local Notation err f g := (fun x : X => f x-g x).
Local Notation shifted z f := (fun x : X => f (z+x)).
Local Notation sub f g := (@total_scalar_lp_subtract R T Leb hLeb p%:E f g).

Theorem giusti_3_6_translated_mollification_lp (f : X -> R) (g : R -> X -> R) :
  L f -> (forall h, 0 < h -> C h f (g h)) ->
  forall eps, 0 < eps -> exists d, 0 < d /\ forall h z, 0 < h -> h < d -> NX z < d ->
    L (err (shifted z (g h)) f) /\ N (err (shifted z (g h)) f) < eps.
Proof.
move=> hf hG eps he.
have hHalf : 0 < eps/2 by rewrite divr_gt0 ?ltr0n.
have [r [hr hR]] := @gt_7_2_mollification_lp_converges R n phi psi hPhi hPsi p hp
  f g hf hG (eps/2) hHalf.
have [r' [hr' hR']] := @giusti_3_6_translate_lp R n p (ltW hp) f hf (eps/2) hHalf.
exists (Num.min r r'); split; first by rewrite lt_min hr hr'.
move=> h z hh hrh hrz.
have /andP[hHr _] : (h < r) && (h < r') by rewrite -lt_min.
have /andP[_ hZr] : (NX z < r) && (NX z < r') by rewrite -lt_min.
have [hGh hNear] := hR h hh hHr.
have [hz hTrans] := hR' z hZr.
have [hShift hEq] := @gt_7_25_scalar_lp_translation R n p (err (g h) f) z (sub _ _ hGh hf).
have eErr : err (shifted z (g h)) f =
  (fun x : X => shifted z (err (g h) f) x + err (shifted z f) f x).
  by apply: funext=> x; rewrite addrA subrK.
rewrite eErr; split.
- exact: (@total_scalar_lp_add R T Leb hLeb p%:E _ _ hShift hz).
have hN := @finite_total_scalar_lp_norm_laws R T Leb hLeb p%:E.
apply: le_lt_trans (function_seminorm_triangle hN hShift hz) _.
have eHalf : eps/2+eps/2=eps.
  have -> : eps/2+eps/2=eps*(2/2) by ring.
  have hTwo : (2:R) != 0 by rewrite pnatr_eq0.
  by rewrite (divff hTwo) mulr1.
by rewrite hEq -eHalf; exact: ltrD hNear hTrans.
Qed.
End BoundaryTranslatedMollificationError.
