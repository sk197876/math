(** Gilbarg and Trudinger (2001), Lemma 7.16, pp. 162–163,
    (7.41). For each segment parameter, the spatial change of
    variables is the homothety about the pole. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanPositiveAffineIntegral MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP RealSubsetIntegralGraph TotalScalarCutoff.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanHomothety.
Variables (R : realType) (n : nat).
Local Notation T := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Variables (U : set T) (x : T) (t : R).
Local Notation F y := (x+t*:(y-x)).
Local Notation V := ((fun y : T => F y) @` U).

Theorem gt_7_16_mean_homothety_integral (f : T -> R) a :
  0 < t ->
  is_measure_subset_integral Leb U (real_total_integrand (fun y : T => f (F y))) a%:E ->
  is_measure_subset_integral Leb V (real_total_integrand f) (t^+n*a)%:E.
Proof.
move=> ht ha.
pose d := x-t*:x.
pose g (y : T) := t^-1*:(y-d).
pose w (y : T) := total_scalar_cutoff U (fun z : T => f (F z)) y.
have eF y : F y = d+t*:y by rewrite /d scalerBr addrA addrAC.
have hFg : cancel (fun y : T => F y) g.
  by move=> y; rewrite /g eF addrC addrA addNr add0r scalerA mulVf ?gt_eqF // scale1r.
have hgF : cancel g (fun y : T => F y).
  by move=> y; rewrite /g eF scalerA mulfV ?gt_eqF // scale1r addrC subrK.
have hOn y : U y -> w y = f (F y) by move=> hy; rewrite /w total_scalar_cutoff_on.
have hOff y : ~ U y -> w y = 0 by move=> hy; rewrite /w total_scalar_cutoff_off.
have hw := (@real_subset_integral_total R T Leb U _ w a%:E hOn hOff).1 ha.
have hI := @euclidean_positive_affine_integral R n d t w a ht hw.
apply: (@real_subset_integral_total R T Leb V f (fun y => w (g y)) _ _ _).2 hI.
- move=> y [z hz <-]; by rewrite hFg hOn.
move=> y hy; apply: hOff=> h.
apply: hy; by exists (g y)=> //; rewrite hgF.
Qed.
End MeanHomothety.
