(** OpenAI (2026), Lemma 2.5. Estimate the error in
    the first variation identity in physical units. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From OpenAI2026aer Require Import ScaledVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarCurvature.
Variables (R : realType) (m : nat) (k : R).

(** Source for [aer_scalar_curvature]: blueprint lt:scalar.
    Keep the coefficient of the field separate from the
    coefficient of its first derivative. *)
Definition aer_scalar_curvature :=
  1/2+2 * m%:R*k^+3+3*Num.sqrt (m%:R : R)*k^+2.

(** Source for [aer_scalar_curvature_nonnegative]: blueprint lt:scalar. *)
Lemma aer_scalar_curvature_nonnegative : 0 <= k -> 0 <= aer_scalar_curvature.
Proof.
move=> kn; rewrite /aer_scalar_curvature.
by rewrite !addr_ge0 ?divr_ge0 ?mulr_ge0 ?sqr_ge0 ?exprn_ge0 ?ler0n ?sqrtr_ge0.
Qed.

(** Source for [aer_scalar_curvature_error]: blueprint lt:scalar,
    first variation estimate. Thinness controls the coefficient
    of the derivative without a uniform bound for the height. *)
Lemma aer_scalar_curvature_error (r e g h f w H : R) :
  0 <= k -> 0 <= e -> 0 <= g -> 0 <= f -> 2*k*r <= 1 ->
  r^+2 + h^+2 <= w -> g <= H -> f <= H ->
  @aer_variation_bound R m k r e g h f <= (2+aer_scalar_curvature)*H*(e+w).
Proof.
move=> kn en gn fn thin high gh fh.
have wn := le_trans (addr_ge0 (sqr_ge0 r) (sqr_ge0 h)) high.
have le : 4*k*r <= 2 by rewrite -mulrA in thin *; lra.
have ep : e <= e+w by rewrite lerDl.
have first := ler_wpM2r gn (le_trans (ler_wpM2r en le) (ler_wpM2l (ler0n R 2) ep)).
have second := @aer_variation_lower_order R m k r e h w kn en high.
have pn := addr_ge0 en wn.
have bd := ler_wpM2l (mulr_ge0 (ler0n R 2) pn) gh.
have cf := ler_wpM2l (mulr_ge0 (aer_scalar_curvature_nonnegative kn) pn) fh.
rewrite mulrAC (mulrDl 2 aer_scalar_curvature (e+w)) (mulrDl _ _ H) /aer_variation_bound.
exact (lerD (le_trans first bd) (le_trans (ler_wpM2r fn second) cf)).
Qed.
End ScalarCurvature.
