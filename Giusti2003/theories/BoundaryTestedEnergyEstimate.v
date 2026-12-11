(** Giusti (2003), Proposition 10.1, pp. 350–351, and (10.7)–(10.8).
    Combine the tested equation, the integrated coefficient identity
    and the frozen principal bound, then absorb the cut-off errors. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import SymmetricForms EllipticSystemForms MeasureUP
  MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic.
From Giusti2003 Require Import BoundaryPrincipalEnergy BoundaryEnergyAbsorption.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestedEnergyEstimate.
Variables (R : realType) (X : choiceType) (H : lmodType R).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable A : X -> S_m H R^o 2.
Variable zeta : X -> R.
Variables P Z : X -> H.
Local Notation B f g := (fun x => elliptic_form_value (A x) (f x) (g x)).
Local Notation W := (giusti_10_1_cutoff_gradient zeta P Z).
Local Notation V := (giusti_10_1_squared_cutoff_gradient zeta P Z).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_10_1_tested_energy_estimate (c : X -> R)
    (alpha M Wnorm Znorm C F a d b s r : R) :
  0 < alpha -> It (B P V) b -> It (B Z Z) d -> It (B W W) a ->
  It c s -> It (fun x => B P V x+c x) (-r) ->
  alpha*Wnorm^+2 <= a -> d <= M*Znorm^+2 ->
  `|s| <= C*(Wnorm+Znorm) -> `|r| <= F*(Wnorm+Znorm) ->
  Wnorm^+2 <= ((2*M+1)/alpha)*Znorm^+2+((alpha+1)/alpha^+2)*(C+F)^+2.
Proof.
move=> hAlpha hb hd ha hs hTest hFrozen hLocal hComm hLoad.
have hMain := @giusti_10_1_integrated_principal_lower_bound R X H mu hMu A zeta P Z
  alpha a b d (Wnorm^+2) (M*Znorm^+2) hb hd ha hFrozen hLocal.
have hPair := real_total_integral_add hMu hb hs.
have e := EFin_inj (measure_integral_unique hPair hTest).
have hB : b <= (C+F)*(Wnorm+Znorm).
  have hsN : -s <= `|s| by rewrite -normrN; exact: ler_norm.
  have hrN : -r <= `|r| by rewrite -normrN; exact: ler_norm.
  have hB := lerD (le_trans hsN hComm) (le_trans hrN hLoad).
  rewrite -mulrDl in hB.
  have eB : b = -s-r by lra.
  by rewrite eB.
apply: (@giusti_10_1_cutoff_energy_absorption R alpha M Wnorm Znorm (C+F) hAlpha).
lra.
Qed.
End TestedEnergyEstimate.
