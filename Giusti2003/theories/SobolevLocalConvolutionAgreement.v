(** Giusti (2003), section 3.4, Theorem 3.12. On a patch with
    a positive interior margin, mollification of the zero extension
    agrees with mollification of a continuous global representative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric InnerNorm
  RealNormUP NormMetric LocalUniquenessExample SmoothingConvolutionUP MeasureVectorIntegralUP.
From GT2001 Require Import LocalMollification.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevLocalConvolutionAgreement.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Variables (U : set X) (K f f' g g' : X -> R) (h : R).
Hypotheses (hK : forall z, h < NX z -> K z=0) (hAgree : forall x, U x -> f x=f' x).
Local Notation Conv := (is_smoothing_convolution GS K).

Lemma giusti_3_12_local_convolution_agreement x :
  @gt_7_3_interior_domain R m U h x -> Conv f g -> Conv f' g' -> g x=g' x.
Proof.
move=> [d [hd hB]] hg hg'.
have e : (fun y : X => (K (x-y)*:(f y : R^o)))=(fun y : X => (K (x-y)*:(f' y : R^o))).
  apply: funext=> y.
  case: (pselect (U y))=> hy; first by rewrite (@hAgree y hy).
  have hDist : h < NX (x-y).
    have hFar : d < NX (y-x).
      rewrite ltNge; apply/negP=> hNear.
      exact: hy (@hB y hNear).
    by rewrite -opprB inner_normN; exact: lt_trans hd hFar.
  by rewrite (@hK (x-y) hDist) !scale0r.
have hI := hg x.
rewrite e in hI.
exact: (measure_vector_integral_unique hI (hg' x)).
Qed.
End SobolevLocalConvolutionAgreement.
