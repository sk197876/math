(** Menne (2013), Theorem 3.2, p. 722. The Neumann perturbation
    after the unperturbed Dirichlet operator has been inverted. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology lra.
From Federer Require Import AlgebraUP AlgebraInverseUP NormAlgebraInverseSeries
  Bilinear RealNormUP NormMetric CompleteMetricUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NearIdentity.
Variables (R : realType) (A : algebra R) (N : A -> R).
Hypothesis hN : is_real_norm N.
Hypothesis hProd : forall x y, N (alg_mul A x y) <= N x * N y.
Hypothesis hComplete : is_complete_metric_space (real_norm_metric_space hN).
Local Notation mul := (alg_mul A).
Local Notation one := (alg_one A).

(** Menne reduces Theorem 3.2 to the frozen operator by a Neumann
    series. Keeping the perturbation norm at most one half gives
    a uniform bound of twice the frozen inverse norm. *)
Theorem menne_3_2_neumann_perturbation (L T E : A) :
  is_two_sided_algebra_inverse L T -> N (mul T E) <= 1 / 2 ->
  exists Z : A, is_two_sided_algebra_inverse (L+E) Z /\ N Z <= 2 * N T.
Proof.
move=> hInv hSmall.
have hlt : N (mul T E) < 1.
  apply: le_lt_trans hSmall _; lra.
have [Z [hZI _]] :=
  @norm_algebra_inverse_perturbation_series R A N hN hProd hComplete L T E hInv hlt.
exists Z; split=> //.
have hEq : Z + mul (mul T E) Z = T.
  have h := f_equal (mul T) hZI.1.
  by rewrite alg_assoc (bilDr (alg_bilinear A)) hInv.2 (bilDl (alg_bilinear A))
    alg_unitl alg_unitr in h.
have hDiff : Z = T - mul (mul T E) Z.
  have e := f_equal (fun v => v - mul (mul T E) Z) hEq.
  by rewrite addrK in e.
have hN0 : 0 <= N Z := real_seminorm_nonnegative hN.1 Z.
have hProdZ : N (mul (mul T E) Z) <= (1 / 2) * N Z.
  exact: le_trans (hProd _ _) (@ler_wpM2r R (N Z) hN0 _ _ hSmall).
have h : N Z <= N T + (1 / 2) * N Z.
  rewrite {1}hDiff.
  apply: le_trans (real_seminorm_triangle hN.1 _ _) _.
  by rewrite (real_seminorm_negate hN.1); exact: lerD (lexx _) hProdZ.
lra.
Qed.
End NearIdentity.
