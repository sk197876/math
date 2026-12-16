(** OpenAI (2026), Lemma 7.1. Normalisation of the constant mode *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitSymbol FitWiener FitLaplacian.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitResolvent.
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


(** Source for [aer_fit_constant]: blueprint eq:ce:inverse.
    The constant function has a single Fourier coefficient. *)
Definition aer_fit_constant (z : C) (k : L) :=
  if k == 0 then z else 0.

(** Source for [aer_fit_constant_bound]: blueprint eq:ce:inverse.
    A constant has the same bound at every order. *)
Lemma aer_fit_constant_bound z t :
  W t (aer_fit_constant z) (N z).
Proof.
move=> A; case: (boolP ((0:L) \in A))=> hit.
- rewrite (big_fsetD1 _ hit) /=.
  rewrite /aer_fit_constant eqxx aer_fit_weight_constant mul1r.
  rewrite [X in _+X]big1_fset ?addr0 //.
  move=> k; rewrite !inE=> /andP[ne _] _.
  by rewrite (negbTE ne) (real_seminorm_zero gn.1) mulr0.
rewrite /aer_fit_constant big1_fset; first exact: complex_modulus_ge0.
move=> k h _.
have ne : k != 0 by apply/eqP=> eqn; move: hit; rewrite -eqn h.
by rewrite (negbTE ne) (real_seminorm_zero gn.1) mulr0.
Qed.

Variable b : coeff.
Hypothesis unit : b 0 = 1.

(** Source for [aer_fit_augmented]: blueprint eq:ce:inverse.
    Add the mean times the bump to the Laplacian. *)
Definition aer_fit_augmented (a : coeff) (k : L) :=
  lap a k+a 0*b k.

(** Source for [aer_fit_resolvent]: blueprint eq:ce:inverse.
    The normalised inverse retains the input mean. *)
Definition aer_fit_resolvent (a : coeff) (k : L) :=
  right b a k+aer_fit_constant (a 0) k.

(** Source for [aer_fit_resolvent_bound]: blueprint
    eq:ce:inverse. The additional constant term is bounded
    by the zeroth coefficient. *)
Theorem aer_fit_resolvent_bound t a M B :
  W t b B -> W t a M ->
  W (t+2) (aer_fit_resolvent a) (((1+m%:R)^+2*(1+B)+1)*M).
Proof.
move=> bb ba.
have le := aer_fit_wiener_coefficient 0 ba.
rewrite aer_fit_weight_constant divr1 in le.
have small := aer_fit_wiener_order (le_refl (t+2)) le (aer_fit_constant_bound (a 0) _).
rewrite mulrDl mul1r -mulrA.
exact (aer_fit_wiener_add (aer_fit_right_inverse_bound bb ba) small).
Qed.

(** Source for [aer_fit_resolvent_right]: blueprint eq:ce:inverse.
    Outside the bump the ordinary Laplace equation holds. *)
Theorem aer_fit_resolvent_right a :
  aer_fit_augmented (aer_fit_resolvent a) = a.
Proof.
have mean : aer_fit_resolvent a 0 = a 0.
  by rewrite /aer_fit_resolvent /right /aer_fit_poisson /aer_fit_constant
    unit mulr1 subrr mulr0 eqxx add0r.
apply: funext=> k; rewrite /aer_fit_augmented mean.
have eqn := @aer_fit_right_inverse_equation R m b a unit k.
rewrite !aer_fit_laplacian_multiplier in eqn *.
have zero : emb (E k)*aer_fit_constant (a 0) k = 0.
  rewrite /aer_fit_constant; case: (eqVneq k 0)=> [->|ne]; last by rewrite mulr0.
  have ez : E 0 = 0.
    apply: big1=> i _; rewrite ffunE.
    by change ((0:R)^+2 = 0); rewrite expr0n.
  by rewrite ez rmorph0 mul0r.
by rewrite /aer_fit_resolvent mulrDr zero addr0 eqn subrK.
Qed.

(** Source for [aer_fit_augmented_injective]: blueprint
    eq:ce:inverse. The zeroth coefficient determines the mean.
    Every other coefficient is determined by the symbol. *)
Lemma aer_fit_augmented_injective : injective aer_fit_augmented.
Proof.
move=> a d eqn.
have same k : - (emb (E k)*a k)+a 0*b k = - (emb (E k)*d k)+d 0*b k.
  have := congr1 (fun t => t k) eqn.
  by rewrite /aer_fit_augmented !aer_fit_laplacian_multiplier.
have ez : E 0 = 0.
  apply: big1=> i _; rewrite ffunE.
  by change ((0:R)^+2 = 0); rewrite expr0n.
have mean := same 0.
rewrite ez rmorph0 !mul0r unit !mulr1 !oppr0 !add0r in mean.
apply: funext=> k; case: (eqVneq k 0)=> [->|nz]; first exact mean.
have ne := lt0r_neq0 (lt_le_trans ltr01 (@aer_fit_symbol_gap R m k nz)).
have z : emb (E k) != 0 by rewrite fmorph_eq0.
apply: (mulfI z); apply: oppr_inj; apply: (addIr (d 0*b k)).
by have := same k; rewrite mean.
Qed.

(** Source for [aer_fit_resolvent_left]: blueprint eq:ce:inverse.
    Recover the input as well as solving the equation. *)
Theorem aer_fit_resolvent_left a :
  aer_fit_resolvent (aer_fit_augmented a) = a.
Proof.
by apply: aer_fit_augmented_injective; rewrite aer_fit_resolvent_right.
Qed.
End FitResolvent.
