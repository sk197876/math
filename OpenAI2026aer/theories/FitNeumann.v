(** OpenAI (2026), Lemma 7.1. Perturbation of the augmented Laplacian *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitSymbol FitWiener FitLaplacian FitResolvent FitIteration.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitNeumann.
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
Local Notation E := (@aer_fit_symbol R m).
Local Notation law := (ComplexScalars.laws R).
Local Notation lap := (@aer_fit_laplacian R m).
Local Notation right := (@aer_fit_right_inverse R m).
Variables (J : Type) (t : int) (b : coeff) (B : R).
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J).
Local Notation P := (@aer_fit_resolvent R m b).
Local Notation Op := (@aer_fit_augmented R m b).
Local Notation H := ((1+m%:R)^+2*(1+B)+1).
Local Notation sub a d := (fun j k => a j k-d j k).
Local Notation zero := (fun (_ : J) (_ : L) => (0:C)).
Hypotheses (unit : b 0 = 1) (bb : W t b B).


(** Source for [aer_fit_resolvent_linear]: blueprint
    eq:ce:inverse. Subtract the equations and use uniqueness
    for the augmented Laplacian. *)
Lemma aer_fit_resolvent_linear a d :
  (fun k => P a k-P d k) = P (fun k => a k-d k).
Proof.
apply: (@aer_fit_augmented_injective R m b unit).
rewrite (@aer_fit_resolvent_right R m b unit).
have first := @aer_fit_resolvent_right R m b unit a.
have second := @aer_fit_resolvent_right R m b unit d.
apply: funext=> k.
have x := congr1 (fun v => v k) first.
have y := congr1 (fun v => v k) second.
rewrite /Op !aer_fit_laplacian_multiplier in x y *.
by rewrite -x -y; ring.
Qed.

Variables (G : field -> field) (e : R) (h : field).
Hypotheses (at0 : G zero = zero) (small : H*e <= 1/2)
  (lip : forall a d A D M, S (t+2) a A -> S (t+2) d D ->
    S (t+2) (sub a d) M -> S t (sub (G a) (G d)) (e*M)).

(** Source for [aer_fit_iteration_map]: blueprint eq:ce:inverse.
    Move the coefficient perturbation to the right of the
    equation and invert the augmented Laplacian. *)
Definition aer_fit_iteration_map (a : field) : field :=
  fun j => P (fun k => h j k-G a j k).
Local Notation T := aer_fit_iteration_map.

(** Source for [aer_fit_neumann_step]: blueprint eq:ce:inverse.
    The product of the multiplier bound and the perturbation
    bound is at most one half. *)
Lemma aer_fit_neumann_step a d A D M :
  S (t+2) a A -> S (t+2) d D ->
  S (t+2) (sub a d) M -> S (t+2) (sub (T a) (T d)) (M/2).
Proof.
move=> ba bd diff j.
have mp := aer_fit_wiener_nonnegative (diff j).
have eqn : (fun k => h j k-G a j k-(h j k-G d j k)) =
    (fun k => -(G a j k-G d j k)).
  by apply: funext=> k; rewrite opprB; ring.
rewrite /T aer_fit_resolvent_linear eqn.
have low := aer_fit_resolvent_bound bb (aer_fit_wiener_negate (@lip a d A D M ba bd diff j)).
apply: (aer_fit_wiener_order (le_refl _) _ low).
have le := ler_wpM2r mp small.
by rewrite mulrA [M/2]mulrC; rewrite div1r in le.
Qed.

(** Source for [aer_fit_neumann]: blueprint eq:ce:inverse.
    The same argument applies at every signed integral order.
    No compactness or differentiability of the input is assumed. *)
Theorem aer_fit_neumann M :
  0 <= M -> S t h M ->
  exists a : field, S (t+2) a (2*(H*M)) /\
    forall j k, Op (a j) k+G a j k = h j k.
Proof.
move=> mp hm.
have bp := aer_fit_wiener_nonnegative bb.
have hp : 0 <= H.
  apply: addr_ge0; last exact: ler01.
  exact (mulr_ge0 (sqr_ge0 _) (addr_ge0 ler01 bp)).
have price := mulr_ge0 (ler0n R 2) (mulr_ge0 hp mp).
have init : S (t+2) (T zero) (2*(H*M)/2).
  move=> j; rewrite /T at0 [2*(H*M)]mulrC mulfK ?pnatr_eq0 //.
  have same : (fun k => h j k-0) = h j by apply: funext=> k; rewrite subr0.
  by rewrite same; exact (aer_fit_resolvent_bound bb (hm j)).
have [a [bound fixed]] := @aer_fit_fixed_point R m J (t+2) T _ price init
  (fun x y D bx by0 => @aer_fit_neumann_step x y _ _ D bx by0).
exists a; split=> // j k.
have solution := congr1 (fun v => v j) fixed.
by rewrite -[a j]solution /T (@aer_fit_resolvent_right R m b unit) subrK.
Qed.

(** Source for [aer_fit_neumann_unique]: blueprint
    eq:ce:inverse. At any order with the smallness estimate,
    the solution is determined among elements of finite norm. *)
Theorem aer_fit_neumann_unique (a d : field) M D :
  0 <= M -> 0 <= D -> S (t+2) a M -> S (t+2) d D ->
  (forall j k, Op (a j) k+G a j k = h j k) ->
  (forall j k, Op (d j) k+G d j k = h j k) ->
  a = d.
Proof.
move=> mp dp ba bd sol1 sol2.
have fixed (u : field) : (forall j k, Op (u j) k+G u j k = h j k) -> T u = u.
  move=> sol; apply: funext=> j.
  have same : (fun k => h j k-G u j k) = Op (u j)
    by apply: funext=> k; rewrite -(sol j k) addrK.
  by rewrite /T same (@aer_fit_resolvent_left R m b unit).
apply: (@aer_fit_system_separated R m J (t+2) a d (M+D) (addr_ge0 mp dp))=> n.
elim: n=> [|n ih].
- by rewrite expr0 mul1r=> j; exact (aer_fit_wiener_subtract (ba j) (bd j)).
have next := aer_fit_neumann_step ba bd ih.
rewrite (fixed _ sol1) (fixed _ sol2) in next.
have same : (1/2)^+n.+1*(M+D) = (1/2)^+n*(M+D)/2 by rewrite exprS; ring.
by rewrite same.
Qed.
End FitNeumann.
