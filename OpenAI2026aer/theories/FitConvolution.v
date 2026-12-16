(** OpenAI (2026), Lemma 7.1. Young's inequality with weights *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From OpenAI2026aer Require Import FitSumUP FitSumLinearity FitSumReindex FitSum FitSumWeighted.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitConvolution.
Variables (R : realType) (I : zmodType) (X Y Z : lmodType R).
Variables (NX : X -> R) (NY : Y -> R) (NZ : Z -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY) (gz : is_real_norm NZ).
Hypothesis complete : is_complete_metric_space (real_norm_metric_space gz).
Variable P : X -> Y -> Z.
Variables (f : I -> X) (g : I -> Y).
Local Notation pair p := (P (f p.1) (g p.2)).
Local Notation row k i := (P (f i) (g (k-i))).


(** Source for [aer_fit_convolution]: blueprint eq:ce:inverse.
    Use the convolution of coefficient families for products of
    functions and multiplication by a smooth coefficient. *)
Definition aer_fit_convolution k :=
  aer_fit_series gz (fun i => row k i).

Variables (u v w : I -> R) (C D : R).
Hypotheses (up : forall i, 0 < u i) (vp : forall i, 0 < v i)
  (wp : forall i, 0 < w i) (weight : forall i j, w (i+j) <= u i*v j)
  (prod : forall x y, NZ (P x y) <= NX x*NY y)
  (left : aer_fit_weighted NX u f C) (right : aer_fit_weighted NY v g D).

(** Source for [aer_fit_convolution_pairs]: blueprint eq:ce:inverse.
    Apply the weight inequality on a finite rectangle. Enlarging
    a finite set to such a rectangle costs nothing. *)
Lemma aer_fit_convolution_pairs (A : {fset I * I}) :
  (\sum_(p <- A) w (p.1+p.2)*NZ (pair p)) <= C*D.
Proof.
have pos i : 0 <= u i*NX (f i) :=
  mulr_ge0 (ltW (up i)) (real_seminorm_nonnegative gx.1 _).
have nonneg : 0 <= C.
  by have := left fset0; rewrite big_seq_fset0.
apply: (@aer_fit_rectangle_bound R I I
  (fun p : I*I => w (p.1+p.2)*NZ (pair p)) (C*D) _ _ A).
- move=> p; exact (mulr_ge0 (ltW (wp _)) (real_seminorm_nonnegative gz.1 _)).
move=> B E.
have positive : 0 <= \sum_(j <- E) v j*NY (g j).
  apply: sumr_ge0=> j _.
  exact (mulr_ge0 (ltW (vp j)) (real_seminorm_nonnegative gy.1 (g j))).
have high := le_trans (ler_wpM2r positive (left B)) (ler_wpM2l nonneg (right E)).
apply: le_trans _ high.
rewrite mulr_suml; apply: ler_sum=> i _; rewrite mulr_sumr.
apply: ler_sum=> j _ /=.
rewrite [u i*_*_]mulrACA.
apply: le_trans (ler_wpM2l (ltW (wp _)) (prod _ _)) _.
exact (ler_wpM2r (mulr_ge0 (real_seminorm_nonnegative gx.1 _)
  (real_seminorm_nonnegative gy.1 _)) (weight _ _)).
Qed.

(** Source for [aer_fit_convolution_change]: blueprint eq:ce:inverse.
    Reindex the double series by the output frequency and the
    first input frequency. *)
Lemma aer_fit_convolution_change (A B : {fset I}) :
  (\sum_(k <- A) \sum_(i <- B) w k*NZ (row k i)) <= C*D.
Proof.
pose h (p : I*I) := (p.2,p.1-p.2).
pose r (p : I*I) := (p.2+p.1,p.1).
have inv : cancel h r by move=> [k i]; rewrite /h /r /= subrK.
pose F := [fset ((k:I),(i:I)) | k in A, i in B].
have le := aer_fit_convolution_pairs (h @` F).
rewrite big_imfset in le; last by move=> p q _ _; exact: (can_inj inv).
rewrite /F aer_fit_sum_rectangle /= /h /= in le.
apply: le_trans _ le; apply: ler_sum=> k _; apply: ler_sum=> i _ /=.
by rewrite [i+(k-i)]addrC subrK.
Qed.

(** Source for [aer_fit_convolution_converges]: blueprint
    eq:ce:inverse. A singleton output frequency in the double
    estimate proves absolute convergence of the defining series. *)
Lemma aer_fit_convolution_converges k :
  aer_fit_sum NZ (fun i => row k i) (aer_fit_convolution k).
Proof.
apply: (aer_fit_series_converges complete (C:=C*D/w k))=> B.
rewrite ler_pdivlMr // mulrC mulr_sumr.
by have := aer_fit_convolution_change [fset k] B; rewrite big_seq_fset1.
Qed.

(** Source for [aer_fit_convolution_bound]: blueprint eq:ce:inverse.
    The two input bounds multiply. Only a one-sided relation
    between the three weights is required. *)
Theorem aer_fit_convolution_bound :
  aer_fit_weighted NZ w aer_fit_convolution (C*D).
Proof.
exact (aer_fit_weighted_rows gz wp aer_fit_convolution_converges
  aer_fit_convolution_change).
Qed.
End FitConvolution.
