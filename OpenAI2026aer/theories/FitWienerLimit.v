(** OpenAI (2026), Lemma 7.1. Convergence of a geometrically dominated series *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From Federer Require Import NormGeometricIncrementLimit NormGeometricLimitError
  GeometricUniformTail.
From OpenAI2026aer Require Import FitWeight FitWiener.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitWienerLimit.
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
Variables (t : int) (a : nat -> coeff) (q M : R).
Hypotheses (ratio : 0 < q < 1) (mp : 0 <= M)
  (step : forall n, W t (fun k => a n.+1 k-a n k) (q^+n*M)).
Local Notation tail n := (q^+n*M/(1-q)).


(** Source for [aer_fit_wiener_tail_positive]: blueprint
    eq:ce:inverse. Each geometric tail is nonnegative. *)
Lemma aer_fit_wiener_tail_positive n : 0 <= tail n.
Proof.
have /andP[qp low] := ratio.
have den : 0 < 1-q by rewrite subr_gt0.
exact (divr_ge0 (mulr_ge0 (exprn_ge0 n (ltW qp)) mp) (ltW den)).
Qed.

(** Source for [aer_fit_wiener_tail_step]: blueprint
    eq:ce:inverse. The error budget decreases by exactly
    the size allotted to the next increment. *)
Lemma aer_fit_wiener_tail_step n :
  tail n-tail n.+1 = q^+n*M.
Proof.
have den : 1-q != 0 by rewrite subr_eq0 eq_sym (lt_eqF (andP ratio).2).
rewrite exprS -mulrBl.
have same : q^+n*M-q*q^+n*M = (q^+n*M)*(1-q) by ring.
by rewrite same mulfK.
Qed.

(** Source for [aer_fit_wiener_finite_tail]: blueprint
    eq:ce:inverse. Sum the bounds on the consecutive differences
    from n up to any later index. *)
Lemma aer_fit_wiener_finite_tail n l :
  (n <= l)%N -> W t (fun k => a l k-a n k) (tail n).
Proof.
move=> nl.
have bound j : W t (fun k => a (n+j)%N k-a n k) (tail n-tail (n+j)%N).
  elim: j=> [|j ih].
  - rewrite addn0 subrr.
    have same : (fun k => a n k-a n k) = (fun _ => 0) by apply: funext=> k; rewrite subrr.
    by rewrite same; exact: aer_fit_wiener_zero.
  rewrite addnS.
  have bd := aer_fit_wiener_add (step (n+j)%N) ih.
  rewrite -{1}(aer_fit_wiener_tail_step (n+j)%N) in bd.
  have same : (fun k => a (n+j)%N.+1 k-a (n+j)%N k+(a (n+j)%N k-a n k)) =
      (fun k => a (n+j)%N.+1 k-a n k) by apply: funext=> k; rewrite addrA subrK.
  have price : tail (n+j)%N-tail (n+j)%N.+1+(tail n-tail (n+j)%N) =
      tail n-tail (n+j)%N.+1 by ring.
  by rewrite same price in bd.
have bd := bound (l-n)%N.
rewrite subnKC // in bd.
apply: (aer_fit_wiener_order (le_refl _) _ bd).
by rewrite lerBlDr lerDl; exact: aer_fit_wiener_tail_positive.
Qed.

(** Source for [aer_fit_wiener_coordinate_limit]: blueprint
    eq:ce:inverse. First use the completeness of the complex
    numbers at each fixed frequency. *)
Lemma aer_fit_wiener_coordinate_limit k :
  exists z : C, forall n, w t k*N (z-a n k) <= tail n.
Proof.
have pos := wp t k.
have small n : N (a n.+1 k-a n k) <= q^+n*(M/w t k).
  by rewrite mulrA; exact (aer_fit_wiener_coefficient k (step n)).
have base := divr_ge0 mp (ltW pos).
have [z lim] := @norm_geometric_increments_converge R CR N gn
  (@complex_scalar_norm_complete R) (fun n => a n k) q _ ratio base small.
have high := @norm_geometric_increments_limit_error R CR N gn (fun n => a n k)
  z q _ ratio base small lim.
exists z=> n; rewrite mulrC -ler_pdivlMr //.
by have := high n; rewrite mulrA mulrAC.
Qed.

(** Source for [aer_fit_wiener_limit]: blueprint eq:ce:inverse.
    Pass every finite weighted estimate to the coefficientwise
    limit. The cardinality occurs only in a term tending to zero. *)
Theorem aer_fit_wiener_limit :
  exists b : coeff, forall n, W t (fun k => b k-a n k) (tail n).
Proof.
have [b point] := choice aer_fit_wiener_coordinate_limit.
exists b=> n A.
pose z := \sum_(k <- A) w t k*N (b k-a n k).
rewrite leNgt; apply/negP=> high.
have ep : 0 < z-tail n by rewrite subr_gt0.
have den : 0 < 1-q by rewrite subr_gt0; exact (andP ratio).2.
have nn := mulr_ge0 (divr_ge0 mp (ltW den)) (ler0n R #|` A|).
have [j small] := geometric_uniform_tail ratio nn ep.
pose l := maxn j n.
have late : (#|` A|)%:R*tail l < z-tail n.
  have late0 := small l (leq_maxl j n).
  rewrite -!mulrA in late0; rewrite mulrC -!mulrA; exact late0.
have le := aer_fit_wiener_finite_tail (leq_maxr j n) A.
have first : z <= (#|` A|)%:R*tail l + tail n.
  have card : (#|` A|)%:R*tail l = \sum_(k <- A) tail l
    by rewrite big_seq_fsetE sumr_const -cardfE mulr_natl.
  rewrite card; apply: le_trans _ (lerD (le_refl _) le).
  rewrite -big_split /=; apply: ler_sum=> k _.
  have tri := real_seminorm_triangle gn.1 (b k-a l k) (a l k-a n k).
  rewrite addrA subrK in tri.
  have scaled := ler_wpM2l (ltW (wp t k)) tri.
  rewrite mulrDr in scaled.
  exact (le_trans scaled (lerD (point k l) (le_refl _))).
by lra.
Qed.
End FitWienerLimit.
