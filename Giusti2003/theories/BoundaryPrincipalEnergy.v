(** Giusti (2003), Proposition 10.1, pp. 350–351, and (10.8).
    Integrate the symmetric cut-off identity and retain the diagonal
    bound after moving the cut-off error to the other side. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import SymmetricForms EllipticSystemForms MeasureUP
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic MeasureIntegralUniqueness.
From Giusti2003 Require Import DifferenceQuotientCutoffEnergy.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section BoundaryPrincipalEnergy.
Variables (R : realType) (X : choiceType) (H : lmodType R).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable A : X -> S_m H R^o 2.
Variable zeta : X -> R.
Variables P Z : X -> H.
Local Notation form x := (elliptic_form_value (A x)).
Local Notation B f g := (fun x => form x (f x) (g x)).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Definition giusti_10_1_cutoff_gradient : X -> H := fun x => zeta x*:P x+Z x.
Definition giusti_10_1_squared_cutoff_gradient : X -> H :=
  fun x => (zeta x)^+2*:P x+(2*zeta x)*:Z x.
Local Notation W := giusti_10_1_cutoff_gradient.
Local Notation V := giusti_10_1_squared_cutoff_gradient.

Lemma giusti_10_1_integrated_cutoff_energy b d :
  It (B P V) b -> It (B Z Z) d -> It (B W W) (b+d).
Proof.
move=> hb hd.
have hSum := real_total_integral_add hMu hb hd.
have e : (fun x => B P V x+B Z Z x) = B W W.
  apply: funext=> x.
  change (form x (P x) (V x)+form x (Z x) (Z x) = form x (W x) (W x)).
  by rewrite /V /W giusti_10_1_cutoff_energy_identity subrK.
by rewrite e in hSum.
Qed.

Theorem giusti_10_1_integrated_principal_lower_bound alpha a b d E c :
  It (B P V) b -> It (B Z Z) d -> It (B W W) a ->
  alpha*E <= a -> d <= c -> alpha*E-c <= b.
Proof.
move=> hb hd ha hLower hUpper.
have h := giusti_10_1_integrated_cutoff_energy hb hd.
have e := EFin_inj (measure_integral_unique ha h).
lra.
Qed.
End BoundaryPrincipalEnergy.
