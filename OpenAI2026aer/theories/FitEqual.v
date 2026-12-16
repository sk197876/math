(** OpenAI (2026), Lemma 7.1. Local identities in negative Fourier orders *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitCommuting FitSecondOrder FitAbsorb FitLocality.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitEqual.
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
Local Notation d := (@aer_fit_differentiate R m).
Local Notation idx := (option 'I_m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation add a b := (fun k => a k+b k).
Local Notation sub a b := (fun k => a k-b k).
Local Notation sq z := (mul z z).


(** Source for [aer_fit_admits]: blueprint ce:fit.
    Only finiteness of the norm matters in a local identity. *)
Definition aer_fit_admits (t : int) (a : coeff) := exists M, W t a M.
Local Notation F0 := aer_fit_admits.

(** Source for [aer_fit_equal]: blueprint ce:fit.
    Equality after insertion of the same cut-off is used
    for the local distributional equations. *)
Definition aer_fit_equal (t : int) (z a b : coeff) :=
  [ /\ F0 t a, F0 t b & mul z a = mul z b ].
Local Notation E := aer_fit_equal.

(** Source for [aer_fit_equal_refl]: blueprint ce:fit.
    Every distribution agrees locally with itself. *)
Lemma aer_fit_equal_refl t z a : F0 t a -> E t z a a.
Proof. by move=> ac; split. Qed.

(** Source for [aer_fit_equal_sym]: blueprint ce:fit.
    Reverse a local identity. *)
Lemma aer_fit_equal_sym t z a b : E t z a b -> E t z b a.
Proof. by move=> [ac bc eqn]; split. Qed.

(** Source for [aer_fit_equal_trans]: blueprint ce:fit.
    Compose identities with the same cut-off. *)
Lemma aer_fit_equal_trans t z a b c : E t z a b -> E t z b c -> E t z a c.
Proof. by move=> [ac _ eqn] [_ cc same]; split=> //; rewrite eqn. Qed.

(** Source for [aer_fit_equal_order]: blueprint ce:fit.
    Retain the identity in a lower order. *)
Lemma aer_fit_equal_order t s z a b : s <= t -> E t z a b -> E s z a b.
Proof.
move=> st [[A ac] [B bc] eqn]; split=> //.
- exists A; exact (aer_fit_wiener_order st (le_refl _) ac).
exists B; exact (aer_fit_wiener_order st (le_refl _) bc).
Qed.

(** Source for [aer_fit_equal_square]: blueprint ce:fit.
    A cut-off can be inserted a second time. *)
Lemma aer_fit_equal_square t z a b :
  F0 `|t| z -> E t z a b -> E t (sq z) a b.
Proof.
move=> [Z zc] [ac bc eqn]; split=> //.
have [A first] := ac; have [B second] := bc.
by rewrite (aer_fit_square zc first) (aer_fit_square zc second) eqn.
Qed.

(** Source for [aer_fit_equal_add]: blueprint ce:fit.
    Add two local identities. *)
Lemma aer_fit_equal_add t z a b c u :
  F0 `|t| z -> E t z a b -> E t z c u -> E t z (add a c) (add b u).
Proof.
move=> [Z zc] [[A ac] [B bc] first] [[H cc] [U uc] second]; split.
- exists (A+H); exact (aer_fit_wiener_add ac cc).
- exists (B+U); exact (aer_fit_wiener_add bc uc).
by rewrite (aer_fit_multiply_add zc ac cc) (aer_fit_multiply_add zc bc uc) first second.
Qed.

(** Source for [aer_fit_equal_subtract]: blueprint ce:fit.
    Subtract two local identities. *)
Lemma aer_fit_equal_subtract t z a b c u :
  F0 `|t| z -> E t z a b -> E t z c u -> E t z (sub a c) (sub b u).
Proof.
move=> [Z zc] [[A ac] [B bc] first] [[H cc] [U uc] second]; split.
- exists (A+H); exact (aer_fit_wiener_subtract ac cc).
- exists (B+U); exact (aer_fit_wiener_subtract bc uc).
by rewrite (aer_fit_multiply_subtract zc ac cc)
  (aer_fit_multiply_subtract zc bc uc) first second.
Qed.

(** Source for [aer_fit_equal_multiply]: blueprint ce:fit.
    Multiplication by a common smooth factor preserves the
    identity since the two multipliers commute. *)
Lemma aer_fit_equal_multiply t z f a b :
  F0 `|t| z -> F0 `|t| f -> E t z a b -> E t z (mul f a) (mul f b).
Proof.
move=> [Z zc] [H fc] [[A ac] [B bc] eqn]; split.
- exists (H*A); exact (aer_fit_multiply_bound fc ac).
- exists (H*B); exact (aer_fit_multiply_bound fc bc).
by rewrite (aer_fit_multiply_interchange zc fc ac)
  (aer_fit_multiply_interchange zc fc bc) eqn.
Qed.

(** Source for [aer_fit_equal_sum]: blueprint ce:fit.
    Sum a finite family of identities. *)
Lemma aer_fit_equal_sum (I : finType) t z (a b : I -> coeff) :
  F0 `|t| z -> (forall i, E t z (a i) (b i)) ->
  E t z (fun k => \sum_i a i k) (fun k => \sum_i b i k).
Proof.
move=> [Z zc] each.
have first i : F0 t (a i) by have [ac _ _] := each i.
have second i : F0 t (b i) by have [_ bc _] := each i.
have [A ac] := choice first.
have [B bc] := choice second.
split.
- exists (\sum_i A i); exact (aer_fit_wiener_sum ac).
- exists (\sum_i B i); exact (aer_fit_wiener_sum bc).
rewrite (@aer_fit_multiply_finite R m I a A t z Z zc ac)
  (@aer_fit_multiply_finite R m I b B t z Z zc bc).
by apply: funext=> k; apply: eq_bigr=> i _; have [_ _ ->] := each i.
Qed.

(** Source for [aer_fit_equal_derivative]: blueprint ce:fit.
    A derivative costs one order. The square of the cut-off
    annihilates the derivative of the difference. *)
Lemma aer_fit_equal_derivative t z a b i :
  F0 (`|t|+1) z -> E (t+1) z a b -> E t (sq z) (d i a) (d i b).
Proof.
move=> [Z zc] [[A ac] [B bc] eqn].
have one := aer_fit_differentiation_bound i ac.
have two := aer_fit_differentiation_bound i bc.
split; [by exists A|by exists B|].
have low : `|t| <= `|t|+1 by rewrite lerDl ler01.
have z0 := aer_fit_wiener_order low (le_refl _) zc.
have z2 := aer_fit_multiply_smooth (normr_ge0 _) z0 z0.
have hi : `|t+1| <= `|t|+1 by have := ler_normD t 1; rewrite normr1.
have z1 := aer_fit_wiener_order hi (le_refl _) zc.
have off : mul z (sub a b) = zero.
  rewrite (aer_fit_multiply_subtract z1 ac bc) eqn.
  by apply: funext=> k; rewrite subrr.
have vanish := aer_fit_partial_local (Some i) zc (aer_fit_wiener_subtract ac bc) off.
rewrite aer_fit_partial_subtract (aer_fit_multiply_subtract z2 one two) in vanish.
apply: funext=> k; apply/eqP; rewrite -subr_eq0.
exact/eqP/(congr1 (fun f => f k) vanish).
Qed.
End FitEqual.
