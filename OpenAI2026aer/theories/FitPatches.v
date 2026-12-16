(** OpenAI (2026), Lemma 7.1. Finite unions of period boxes *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitConjugate FitBox FitRescale FitResolvent FitMonomial.
From Federer Require Import GrassmannAbbreviations CircularTrigonometryUP
  CircularTrigonometrySealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPatches.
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
Local Notation cube := (@aer_fit_cube R m).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation unit := (@aer_fit_constant R m 1).
Local Notation pi := (@CircularTrigonometry.half_period R).
Variable d : nat.
Local Notation t := d%:Z.


(** Source for [aer_fit_box_union]: blueprint eq:ce:inverse.
    Combine the box cut-offs by the polynomial a+b-ab.
    The value is one wherever at least one of the cut-offs
    is one, and zero where all of them vanish. *)
Theorem aer_fit_box_union (r : R) (S : seq E) :
  0 < r -> (forall c, c \in S -> forall i, `|c i|+r+r < pi) ->
  exists a A, [ /\ W t a A,
    (forall x, cube x -> forall c, c \in S ->
      (forall i, `|x i-c i| <= r) -> V a x = 1) &
    forall x, cube x -> V a x != 0 ->
      exists c, c \in S /\ forall i, `|x i-c i| < r+r ].
Proof.
move=> rp.
have tp : (0:int) <= t by [].
elim: S=> [|c S ih] room.
- exists zero,0; split; first exact (@aer_fit_wiener_zero R m t).
  + by move=> x _ y; rewrite in_nil.
  move=> x _.
  have bd := aer_fit_function_bound x tp (@aer_fit_wiener_zero R m t).
  have eqn : V zero x == 0 by rewrite -complex_modulus_eq0 eq_le bd complex_modulus_ge0.
  by rewrite eqn.
have atc := room c (mem_head _ _).
have rest y (hy : y \in S) : forall i, `|y i|+r+r < pi.
  apply: (room y); by rewrite in_cons hy orbT.
have [a [A [ac plateau support]]] := ih rest.
have [v [M [mp _ inner outer cut]]] := @aer_fit_box R m c r r d rp rp atc.
have [b [bc init]] := @aer_fit_cutoff_coefficients R m d v M cut.
pose f : coeff := fun k => a k+b k-mul a b k.
have eqn x (cx : cube x) : V f x = V a x+v x-V a x*v x.
  by rewrite /f (aer_fit_value_subtract x tp (aer_fit_wiener_add ac bc)
    (aer_fit_multiply_smooth tp ac bc)) (aer_fit_value_add x tp ac bc)
    (aer_fit_value_multiply x tp ac bc) (init x cx).
exists f,(A+M+A*M); split.
- exact (aer_fit_wiener_subtract (aer_fit_wiener_add ac bc)
    (aer_fit_multiply_smooth tp ac bc)).
- move=> x cx y; rewrite in_cons=> /orP[/eqP->|hy] hit.
  + by rewrite (eqn x cx) (inner x hit) mulr1 addrAC subrr add0r.
  by rewrite (eqn x cx) (plateau x cx y hy hit) mul1r addrK.
move=> x cx nz.
case: (eqVneq (V a x) 0)=> [old|hit].
- exists c; split; first exact: mem_head.
  move=> i; rewrite ltNge; apply/negP=> wide.
  by move: nz; rewrite (eqn x cx) old (outer x i wide) mul0r subr0 add0r eqxx.
have [y [hy close]] := support _ cx hit.
by exists y; split=> //; rewrite in_cons hy orbT.
Qed.

(** Source for [aer_fit_real_plateau]: blueprint eq:ce:inverse.
    Multiplication by the conjugate preserves the plateau
    and cannot enlarge the support. *)
Lemma aer_fit_real_plateau a A :
  W t a A -> exists b, [ /\ W t b (A*A), star b = b,
    (forall x, V a x = 1 -> V b x = 1) &
    forall x, V b x != 0 -> V a x != 0 ].
Proof.
move=> ac.
have tp : (0:int) <= t by [].
have bc := aer_fit_conjugate_bound ac.
have smooth : W `|t| a A by rewrite (ger0_norm tp).
exists (mul a (star a)); split.
- exact (aer_fit_multiply_smooth tp ac bc).
- by rewrite (aer_fit_conjugate_product smooth bc) aer_fit_conjugate_twice
    (aer_fit_multiply_commute tp bc ac).
- move=> x hit.
  have one : conjugate (1:C) = 1 by rewrite -[1](@rmorph1 _ _ emb) conjugate_real.
  by rewrite (aer_fit_value_multiply x tp ac bc) (aer_fit_conjugate_value x tp ac)
    hit one mul1r.
move=> x nz; apply/eqP=> off.
by move: nz; rewrite (aer_fit_value_multiply x tp ac bc) off mul0r eqxx.
Qed.
End FitPatches.
