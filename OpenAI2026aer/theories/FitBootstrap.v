(** OpenAI (2026), Lemma 7.1. Interior gain from the commutator identity *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From Federer Require Import NormGeometricIncrementLimit NormGeometricLimitError
  GeometricUniformTail.
From OpenAI2026aer Require Import FitWeight FitWiener FitIteration FitCommutator.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitBootstrap.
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
Variable J : Type.
Local Notation field := (J -> coeff).
Local Notation W := (@aer_fit_wiener R m).
Local Notation S := (@aer_fit_system R m J).
Variables (P B U V : field -> field) (s : int) (d : nat) (K : R).
Local Notation x a n := (iter n B a).
Local Notation level n := (s+(n:nat)%:Z).
Local Notation mix := (@aer_fit_combination R m J).
Local Notation pairs := aer_fit_pairs.
Hypotheses (kp : 0 <= K)
  (cut : forall n, (n < d)%N -> forall f A, S (level n) f A -> S (level n) (B f) (K*A))
  (one : forall n, (n < d)%N -> forall f A,
    S (level n) f A -> S (level n-1) (U f) (K*A))
  (two : forall n, (n = 0%N \/ (n.+1 < d)%N) -> forall f A,
    S (level n) f A -> S (level n) (V f) (K*A))
  (gain : forall n, (n < d)%N -> forall f A D, 0 <= A -> 0 <= D ->
    S (level n) f A -> S (level n-1) (P f) D -> S (level n+1) f (K*(A+D))).

(** Source for [aer_fit_interior_cost]: blueprint eq:ce:inverse.
    Keep the last two constants of the iteration. They depend
    only on the common bound K and the number of steps. *)
Fixpoint aer_fit_interior_cost (n : nat) : (R*R)%type :=
  if n is m0.+1 then
    let a := (aer_fit_interior_cost m0).1 in
    let b := (aer_fit_interior_cost m0).2 in
    (K*(K*a+(m0.+1%:R*(K*a)+(pairs m0.+1)%:R*(K*b))),a)
  else (1,1).
Local Notation cost := aer_fit_interior_cost.

(** Source for [aer_fit_interior_state]: blueprint eq:ce:inverse.
    The estimate is uniform over all inputs satisfying the local
    homogeneous equation in its commutator form. *)
Definition aer_fit_interior_state (n : nat) (A : R) :=
  forall (a : field) M, 0 <= M -> S s a M ->
    (forall p : nat, P (x a p.+1) = mix p.+1 (pairs p.+1)
      (U (x a p)) (V (x a p.-1))) ->
    S (level n) (x a n) (A*M).
Local Notation state := aer_fit_interior_state.

(** Source for [aer_fit_interior_step]: blueprint eq:ce:inverse.
    The two terms in the commutator formula have orders one and
    zero. The two most recent estimates therefore put the right side
    in the space needed for a further derivative. *)
Lemma aer_fit_interior_step n A D :
  (n < d)%N -> 0 <= A -> 0 <= D ->
  state n A -> state n.-1 D ->
  let E := K*(K*A+(n.+1%:R*(K*A)+(pairs n.+1)%:R*(K*D))) in
  0 <= E /\ state n.+1 E.
Proof.
move=> nd ap dp current previous.
pose p := (n.+1%:R:R).
pose q := ((pairs n.+1)%:R:R).
pose G := p*(K*A)+q*(K*D).
have ka := mulr_ge0 kp ap.
have kd := mulr_ge0 kp dp.
have gp : 0 <= G := addr_ge0 (mulr_ge0 (ler0n R _) ka) (mulr_ge0 (ler0n R _) kd).
change (0 <= K*(K*A+G) /\ state n.+1 (K*(K*A+G))).
split; first exact (mulr_ge0 kp (addr_ge0 ka gp)).
move=> a M mp ac eqn.
have now0 := current a M mp ac eqn.
have old := previous a M mp ac eqn.
have recent := @cut n nd _ _ now0.
have first := @one n nd _ _ now0.
have pred_small (l : nat) : (l < d)%N -> l.-1 = 0%N \/ (l.-1.+1 < d)%N.
  by case: l=> [|l] lt; [left|right].
have prev := @two n.-1 (pred_small n nd) _ _ old.
have pred (l : nat) : (l <= l.-1.+1)%N by case: l.
have order : level n-1 <= level n.-1.
  rewrite lerBlDr -addrA lerD2l.
  have plus : (n.-1%:Z+1 : int) = n.-1.+1%:Z by rewrite addrC.
  by rewrite plus lez_nat; exact: pred.
have second j := aer_fit_wiener_order order (le_refl _) (prev j).
have rhs : S (level n-1) (P (x a n.+1)) (G*M).
  rewrite eqn /G /p /q mulrDl -!mulrA.
  exact (aer_fit_combination_bound _ _ first second).
have bound := @gain n nd (x a n.+1) (K*(A*M)) (G*M)
  (mulr_ge0 kp (mulr_ge0 ap mp)) (mulr_ge0 gp mp) recent rhs.
have up : level n.+1 = level n+1 by rewrite -addrA [n%:Z+1]addrC.
by rewrite up -mulrA mulrDl -[K*A*M]mulrA.
Qed.

(** Source for [aer_fit_interior]: blueprint eq:ce:inverse.
    Iterate from a possibly negative initial order. The
    constant depends on the uniform operator bounds and number
    of steps, independently of the size of the input. *)
Theorem aer_fit_interior : 0 <= (cost d).1 /\ state d (cost d).1.
Proof.
have start : state 0 1 by move=> a M mp ac eqn; rewrite mul1r addr0.
have all n : (n <= d)%N ->
    (0 <= (cost n).1 /\ state n (cost n).1) /\
    (0 <= (cost n).2 /\ state n.-1 (cost n).2).
  elim: n=> [|n ih] low.
  - by split; split=> //; exact: ler01.
  have [[ap now0] [dp old]] := ih (leq_trans (leqnSn n) low).
  split; last exact (conj ap now0).
  exact (aer_fit_interior_step low ap dp now0 old).
exact (all d (leqnn _)).1.
Qed.
End FitBootstrap.
