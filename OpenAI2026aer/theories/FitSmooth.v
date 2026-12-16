(** OpenAI (2026), Lemma 7.1. Euclidean differentiability of a local Fourier expansion *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional.
From Federer Require Import FiniteCoordinates ComplexScalarCoordinateBounds Hom NormDifferentialUP
  NormDifferentialLocal NormClassOneUP NormRegularity NormPartialDerivative
  CoordinateClassSuccessor.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric.
From Federer Require Import GrassmannAbbreviations HilbertFormCompactness.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSmooth.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation wp := (@aer_fit_weight_positive R m).
Local Notation coeff := (L -> C).

Local Notation W := (@aer_fit_wiener R m).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_character R m).
Local Notation V := (@aer_fit_function R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation phase := (@aer_fit_phase R).
Local Notation freq k h := (\sum_(i<m) nu k i*(h : E) i).
Local Notation dir := (@aer_fit_direction R m).
Local Notation re := (@ComplexScalars.re R).
Local Notation law := (ComplexScalars.laws R).
Local Notation gE := (inner_norm_real_norm ip).
Local Notation D := (@aer_fit_directional R m).
Variables (Y : lmodType R) (NY : Y -> R).
Hypothesis gy : is_real_norm NY.
Variable v : Y.
Hypothesis unit : NY v <= 1.

(** Source for [aer_fit_real_field]: blueprint eq:ce:inverse.
    Take a real coordinate of a series in a fixed range direction. *)
Definition aer_fit_real_field (a : coeff) (x : E) := re (V a x) *: v.
Local Notation f := aer_fit_real_field.

(** Source for [aer_fit_real_bound]: blueprint eq:ce:inverse.
    Projection onto the real part and insertion in a unit
    direction do not increase the estimate. *)
Lemma aer_fit_real_bound (z : C) : NY (re z *: v) <= N z.
Proof.
rewrite (real_seminorm_scale gy.1).
exact (le_trans (ler_piMr (normr_ge0 _) unit) (complex_modulus_real_part_bound z)).
Qed.

(** Source for [aer_fit_real_differential]: blueprint eq:ce:inverse.
    The quadratic remainder gives a Fréchet derivative. Its
    value in every direction is another Fourier expansion. *)
Theorem aer_fit_real_differential a A x :
  W 2 a A -> exists H : Hom E Y,
    has_norm_differential NO NY setT (f a) x H /\
    forall h, H h = f (D h a) x.
Proof.
move=> ac.
have ap := aer_fit_wiener_nonnegative ac.
have one : (1:int) <= 2 by [].
have low := aer_fit_wiener_order one (le_refl _) ac.
pose L (h : E) := re (dir a x h) *: v.
have lin : linear L.
  move=> s h g; rewrite /L aer_fit_directional_linear
    (complex_re_add law) (complex_re_scale law) scalerDl scalerA.
  done.
have eqn h : L h = f (D h a) x
  by rewrite /f (aer_fit_directional_value h x low).
exists (@HomMap R E Y L (asboolT lin)); split; last exact eqn.
constructor.
- by exists 1; split=> //; exact: ltr01.
- exists A; split=> // h.
  change (is_true (NY (L h) <= A*NO h)).
  rewrite (eqn h) mulrC.
  exact (le_trans (aer_fit_real_bound _) (aer_fit_function_bound x (le_refl 0)
    (@aer_fit_directional_bound R m 0 a A h low))).
move=> e ep.
have pos : 0 < 1+4*A by rewrite ltr_wpDr ?ltr01 ?mulr_ge0 ?ler0n.
exists (e/(1+4*A)); split; first exact (divr_gt0 ep pos).
move=> h _ small.
change (is_true (NY (f a (x+h)-f a x-L h) <= e*NO h)).
have same : f a (x+h)-f a x-L h =
    re (V a (x+h)-V a x-dir a x h) *: v.
  by rewrite /f /L !(complex_re_add law) !re_neg !scalerBl.
rewrite same.
apply: le_trans (le_trans (aer_fit_real_bound _) (aer_fit_remainder_bound x h ac)) _.
have hn := inner_norm_nonnegative ip h.
rewrite ltr_pdivlMr // in small.
have rate : 4*A*NO h <= e by rewrite [NO h*_]mulrC mulrDl mul1r in small; lra.
have step : 4*NO h^+2*A = 4*A*NO h*NO h by ring.
rewrite step; exact (ler_wpM2r hn rate).
Qed.

(** Source for [aer_fit_real_continuous]: blueprint eq:ce:inverse.
    Continuity follows from differentiability on the entire space. *)
Lemma aer_fit_real_continuous a A :
  W 2 a A -> norm_class_zero NO NY setT (f a).
Proof.
move=> ac x _; have [H [dh _]] := aer_fit_real_differential x ac.
exact (conj (norm_differential_interior dh) (norm_differential_continuous_at gy dh)).
Qed.

(** Source for [aer_fit_real_smooth]: blueprint eq:ce:inverse.
    Induct on the order with the coordinate criterion for
    higher differentiability. Two spare orders suffice. *)
Theorem aer_fit_real_smooth k a A :
  W (k.+2%:Z) a A -> norm_class gE gy setT (f a) k.
Proof.
elim: k a=> [|k ih] a ac.
- by apply/norm_class_zeroP; exact (aer_fit_real_continuous ac).
have low : (2:int) <= k.+3%:Z by [].
have ac0 := aer_fit_wiener_order low (le_refl _) ac.
pose col (i : 'I_m) := D (@coordinate_basis R m i) a.
apply: (@norm_class_successor_coordinate_fields R m Y NY gy (f a)
  (fun i => f (col i)) k (aer_fit_real_continuous ac0)).
- move=> x i.
  have [H [dh eqn]] := aer_fit_real_differential x ac0.
  rewrite /col -(eqn _).
  exact (norm_differential_partial gE gy dh i).
move=> i.
have same : (k.+2%:Z+1 : int) = k.+3%:Z by rewrite addrC.
have bd : W (k.+2%:Z+1) a A by rewrite same.
have le := aer_fit_directional_bound (@coordinate_basis R m i) bd.
rewrite euclidean_coordinate_unit_norm mul1r in le.
exact (ih _ le).
Qed.
End FitSmooth.
