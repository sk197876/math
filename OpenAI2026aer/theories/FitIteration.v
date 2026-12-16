(** OpenAI (2026), Lemma 7.1. Contractions on systems of coefficient families *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From Federer Require Import NormGeometricIncrementLimit NormGeometricLimitError
  GeometricUniformTail.
From OpenAI2026aer Require Import FitWeight FitWiener FitWienerLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitIteration.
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
Variables (J : Type) (t : int).
Local Notation field := (J -> coeff).
Local Notation W := (@aer_fit_wiener R m t).
Local Notation half := (1/2:R).


(** Source for [aer_fit_system]: blueprint eq:ce:inverse.
    Use the same weighted bound for each of the components.
    This is also convenient for systems of equations. *)
Definition aer_fit_system (a : field) M := forall j, W (a j) M.
Local Notation S := aer_fit_system.
Local Notation sub a b := (fun j k => a j k-b j k).
Local Notation zero := (fun (_ : J) (_ : L) => (0:C)).

(** Source for [aer_fit_system_reverse]: blueprint eq:ce:inverse.
    Reversing the difference preserves the bound. *)
Lemma aer_fit_system_reverse (a b : field) M :
  S (sub a b) M -> S (sub b a) M.
Proof.
move=> bd j.
have same : (fun k => b j k-a j k) = (fun k => -(a j k-b j k))
  by apply: funext=> k; rewrite opprB.
by rewrite same; exact (aer_fit_wiener_negate (bd j)).
Qed.

(** Source for [aer_fit_system_triangle]: blueprint eq:ce:inverse.
    The triangle inequality holds in every component. *)
Lemma aer_fit_system_triangle (a b d : field) M D :
  S (sub a b) M -> S (sub b d) D -> S (sub a d) (M+D).
Proof.
move=> ab bd j.
have same : (fun k => a j k-b j k+(b j k-d j k)) = (fun k => a j k-d j k)
  by apply: funext=> k; rewrite addrA subrK.
by rewrite -same; exact (aer_fit_wiener_add (ab j) (bd j)).
Qed.

(** Source for [aer_fit_system_separated]: blueprint
    eq:ce:inverse. Geometric error bounds force equality of
    every coefficient. *)
Lemma aer_fit_system_separated (a b : field) M :
  0 <= M -> (forall n, S (sub a b) (half^+n*M)) -> a = b.
Proof.
move=> mp bd; apply: funext=> j; apply: funext=> k.
have ratio : 0 < half < 1 by apply/andP; split; lra.
case: (eqVneq (a j k) (b j k))=> // ne.
have nz : a j k-b j k != 0 by rewrite subr_eq0.
have pos := mulr_gt0 (wp t k) (complex_modulus_gt0 nz).
have [n small] := geometric_uniform_tail ratio mp pos.
have le := bd n j [fset k].
rewrite big_seq_fset1 in le.
by have := lt_le_trans (small n (leqnn _)) le; rewrite ltxx.
Qed.

Variables (T : field -> field) (A : R).
Hypotheses (ap : 0 <= A) (initial : S (T zero) (A/2))
  (lip : forall a b M, S a A -> S b A -> S (sub a b) M ->
    S (sub (T a) (T b)) (M/2)).
Local Notation x n := (iter n T zero).

(** Source for [aer_fit_iteration_ball]: blueprint
    eq:ce:inverse. The first step and the contraction constant
    each consume half of the bound. *)
Lemma aer_fit_iteration_ball n : S (x n) A.
Proof.
have initial0 : S zero A.
  move=> j; exact (aer_fit_wiener_order (le_refl _) ap (@aer_fit_wiener_zero R m t)).
elim: n=> [|n ih]; first exact initial0.
have diff : S (sub (x n) zero) A.
  move=> j; have same : (fun k => x n j k-0) = x n j by apply: funext=> k; rewrite subr0.
  by rewrite same; exact (ih j).
have near := @lip (x n) zero A ih initial0 diff.
rewrite iterS; move=> j.
have same : (fun k => T (x n) j k-T zero j k+T zero j k) = T (x n) j
  by apply: funext=> k; rewrite subrK.
by have := aer_fit_wiener_add (near j) (initial j); rewrite same -splitr.
Qed.

(** Source for [aer_fit_iteration_step]: blueprint eq:ce:inverse.
    Consecutive differences form a geometrically dominated
    series at the prescribed order. *)
Lemma aer_fit_iteration_step n :
  S (sub (x n.+1) (x n)) (half^+n*(A/2)).
Proof.
elim: n=> [|n ih].
- rewrite expr0 mul1r=> j.
  have same : (fun k => x 1%N j k-x 0%N j k) = T zero j
    by apply: funext=> k; rewrite iterS iter0 subr0.
  by rewrite same; exact (initial j).
have le := @lip (x n.+1) (x n) _ (aer_fit_iteration_ball _)
  (aer_fit_iteration_ball _) ih.
have next : half^+n.+1*(A/2) = half^+n*(A/2)/2 by rewrite exprS; ring.
rewrite next.
exact le.
Qed.

(** Source for [aer_fit_fixed_point]: blueprint eq:ce:inverse.
    Pass to the limits of the iterates and use the same
    contraction bound to prove the equation. *)
Theorem aer_fit_fixed_point : exists a, S a A /\ T a = a.
Proof.
have ratio : 0 < half < 1 by apply/andP; split; lra.
have hp : 0 <= A/2 by move: ap; lra.
have each j := @aer_fit_wiener_limit R m t (fun n => x n j)
  half (A/2) ratio hp (fun n => aer_fit_iteration_step n j).
have [a all] := choice each.
have tail n : S (sub a (x n)) (half^+n*A).
  move=> j; have le := all j n.
  have same : half^+n*(A/2)/(1-half) = half^+n*A.
    have den : 1-half = 1/2 by lra.
    rewrite den !div1r invrK -mulrA.
    by rewrite divfK ?pnatr_eq0.
  by rewrite same in le.
have ok : S a A.
  move=> j; have le := tail 0%N j.
  have same : (fun k => a j k-x 0%N j k) = a j by apply: funext=> k; rewrite iter0 subr0.
  by rewrite same expr0 mul1r in le.
exists a; split=> //.
apply: (aer_fit_system_separated ap)=> n.
have first := @lip a (x n) _ ok (aer_fit_iteration_ball _) (tail n).
have second := aer_fit_system_reverse (tail n.+1).
rewrite iterS in second.
have total := aer_fit_system_triangle first second.
have same : half^+n*A/2+half^+n.+1*A = half^+n*A.
  rewrite exprS -[half*_*A]mulrA [half*_]mulrC !div1r.
  exact (esym (splitr _)).
by rewrite same in total.
Qed.
End FitIteration.
