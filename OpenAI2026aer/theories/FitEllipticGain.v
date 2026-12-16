(** OpenAI (2026), Lemma 7.1. One order of elliptic regularity on the torus *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitSymbol FitWiener FitLaplacian FitResolvent FitIteration FitNeumann.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitEllipticGain.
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
Variables (G : field -> field) (e : R).
Local Notation L0 a j k := (lap (a j) k+G a j k).
Local Notation Lip s := (forall a d A D M, S (s+2) a A -> S (s+2) d D ->
  S (s+2) (sub a d) M -> S s (sub (G a) (G d)) (e*M)).
Hypotheses (unit : b 0 = 1) (bb : W (t+1) b B)
  (at0 : G zero = zero) (small : H*e <= 1/2)
  (low : Lip t) (high : Lip (t+1)).

(** Source for [aer_fit_elliptic_gain]: blueprint eq:ce:inverse.
    Add the mean term to the known right side, solve at the
    higher order and identify this solution by uniqueness at
    the lower order. *)
Theorem aer_fit_elliptic_gain a A D :
  0 <= A -> 0 <= D -> S (t+2) a A ->
  S (t+1) (fun j k => L0 a j k) D ->
  S (t+2+1) a (2*(H*(D+A*B))).
Proof.
move=> ap dp ac eqn.
have bp := aer_fit_wiener_nonnegative bb.
pose h (j : J) k := L0 a j k+a j 0*b k.
have hm : S (t+1) h (D+A*B).
  move=> j.
  have coeff0 := aer_fit_wiener_coefficient 0 (ac j).
  rewrite aer_fit_weight_constant divr1 in coeff0.
  have term := aer_fit_wiener_scale (a j 0) bb.
  have cap := aer_fit_wiener_order (le_refl _) (ler_wpM2r bp coeff0) term.
  exact (aer_fit_wiener_add (eqn j) cap).
have cost := addr_ge0 dp (mulr_ge0 ap bp).
have [d [bound sol]] := @aer_fit_neumann R m J (t+1) b B unit bb G e h
  at0 small high _ cost hm.
have weak : t <= t+1 by rewrite lerDl ler01.
have lowb := aer_fit_wiener_order weak (le_refl _) bb.
have wc : S (t+2) d (2*(H*(D+A*B))).
  by move=> j; exact (aer_fit_wiener_order (lerD weak (le_refl _)) (le_refl _) (bound j)).
have same j k : Op (a j) k+G a j k = h j k by rewrite /Op /h addrAC.
have hp : 0 <= H.
  exact (addr_ge0 (mulr_ge0 (sqr_ge0 _) (addr_ge0 ler01 bp)) ler01).
have price := mulr_ge0 (ler0n R 2) (mulr_ge0 hp cost).
have id := @aer_fit_neumann_unique R m J t b B unit lowb G e h
  small low a d _ _ ap price ac wc same sol.
by rewrite id addrAC.
Qed.

(** Source for [aer_fit_elliptic_step]: blueprint eq:ce:inverse.
    Express the gain in terms of the starting order of the
    solution, which may be negative. *)
Theorem aer_fit_elliptic_step s a A D :
  s = t+2 ->
  0 <= A -> 0 <= D -> S s a A ->
  S (s-1) (fun j k => L0 a j k) D ->
  S (s+1) a (2*(H*(D+A*B))).
Proof.
move=> -> ap dp ac eqn.
have level : t+2-1 = t+1 by rewrite -addrA.
rewrite level in eqn.
exact (aer_fit_elliptic_gain ap dp ac eqn).
Qed.
End FitEllipticGain.
