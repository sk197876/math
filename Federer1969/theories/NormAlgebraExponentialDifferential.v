(** Federer (1969), 5.4.11, p. 633. The first differential of
    the exponential at zero is the identity endomorphism. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology sequences ring.
From Federer Require Import TensorUP Hom AlgebraUP AlgebraPowers DividedBinomial RealNormUP
  NormMetric NormDifferentialUP NormGeometricLimitError.
From Federer Require Import FactorialSeriesGeometricBound
  NormAlgebraExponentialSeries NormAlgebraExponentialAddition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ExponentialDifferential.
Variables (R : realType) (A : algebra R) (N : A -> R) (hN : is_real_norm N).
Hypothesis hM : forall x y, N (alg_mul A x y) <= N x * N y.
Local Notation S := (@norm_algebra_exponential_partial R A).
Local Notation T := (real_norm_metric_space hN).
Variable E : A -> A.
Hypothesis hE : forall x, (fun n => (S x n : T)) @ \oo --> (E x : T).

(** Source for [norm_algebra_exponential_quadratic_remainder]:
    5.4.11, p. 633. The differential of the corrected frame at zero. This
    supporting lemma bounds the remainder after the unit and linear term
    in the exponential series. *)
Lemma norm_algebra_exponential_quadratic_remainder :
  exists C : R, 0 <= C /\ forall x, N x <= 1 ->
    N (E x - alg_one A - x) <= C * (N x)^+2.
Proof.
have [B [hB hBnd]] := factorial_series_geometric_bound (R:=R) ler01.
pose one := alg_one A.
pose u := N one.
have hu : 0 <= u := real_seminorm_nonnegative hN.1 one.
pose q := (1/2:R).
have hq : 0 < q < 1.
  apply/andP; split; rewrite /q; first by rewrite divr_gt0 ?ltr0n.
  by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have hDen : 0 < 1-q by rewrite subr_gt0; exact (andP hq).2.
exists (B*u/(1-q)); split; first exact (divr_ge0 (mulr_ge0 hB hu) (ltW hDen)).
move=> x hx.
have hx0 := real_seminorm_nonnegative hN.1 x.
pose a := (N x)^+2 * B * u.
have ha : 0 <= a by rewrite !mulr_ge0 ?exprn_ge0.
have hInc n : N (S x (n.+2).+1 - S x n.+2) <= q^+n * a.
  rewrite /S big_ord_recr /= addrC addrK.
  apply: le_trans (@norm_algebra_divided_power_bound R A N hN hM x (N x) n.+2 hx0 (lexx _)) _.
  have hpow : (N x)^+n.+2 <= (N x)^+2.
    rewrite -[n.+2]add2n exprD.
    by move: (ler_wpM2l (exprn_ge0 2 hx0) (exprn_ile1 n hx0 hx)); rewrite mulr1.
  have hd : 0 <= ((n.+2`!)%:R:R)^-1 by rewrite invr_ge0 ler0n.
  apply: le_trans (ler_wpM2r hu (ler_wpM2r hd hpow)) _.
  have hdrop : q^+n.+2 <= q^+n.
    rewrite -[n.+2]addn2 exprD.
    have hb := ler_wpM2l (exprn_ge0 n (ltW (andP hq).1))
      (exprn_ile1 2 (ltW (andP hq).1) (ltW (andP hq).2)).
    by rewrite mulr1 in hb.
  have hF : ((n.+2`!)%:R:R)^-1 <= q^+n * B.
    have hF0 : ((n.+2`!)%:R:R)^-1 <= q^+n.+2 * B.
      have hb := hBnd n.+2.
      change (is_true ((1:R)^+n.+2 / (n.+2`!)%:R <= q^+n.+2 * B)) in hb.
      by rewrite expr1n mul1r in hb.
    exact (le_trans hF0 (ler_wpM2r hB hdrop)).
  have hBound := ler_wpM2r hu (ler_wpM2l (exprn_ge0 2 hx0) hF).
  have eBound : (N x)^+2 * (q^+n * B) * u = q^+n * a by rewrite /a; ring.
  by move: hBound; rewrite eBound.
have hShift : (fun n => (S x n.+2 : T)) @ \oo --> (E x : T).
  move=> W hW.
  have [j _ hj] := @hE x W hW.
  exists j; first exact I.
  move=> n hn; exact (hj n.+2 (leq_trans hn (leq_trans (leqnSn n) (leqnSn n.+1)))).
have hLimit := @norm_geometric_increments_limit_error R A N hN
  (fun n => S x n.+2) (E x) q a hq ha hInc hShift 0%N.
have ex : S x 2 = one+x.
  rewrite /S !big_ord_recr big_ord0 /= add0r /divided_power.
  have hfact : (1`!%:R:R) = 1 by rewrite /= mulr1n.
  by rewrite fact0 hfact !invr1 !scale1r algebra_power0 algebra_power1.
rewrite ex opprD addrA expr0 mul1r /a in hLimit.
have eBound : (N x)^+2 * B * u / (1-q) = B*u/(1-q) * (N x)^+2 by ring.
by move: hLimit; rewrite eBound.
Qed.

(** Source for [norm_algebra_exponential_differential_at_zero]:
    5.4.11, p. 633. The term contributed by the exponential to the
    differential of the corrected frame. Direct formalisation of its
    identity differential at zero. *)
Theorem norm_algebra_exponential_differential_at_zero :
  has_norm_differential N N setT E 0 (hom_of_linear (linear_id A)).
Proof.
have [C [hC hRem]] := norm_algebra_exponential_quadratic_remainder.
constructor.
- exists 1; split; first exact ltr01; by move=> x _.
- exists 1; split; first exact ler01; by move=> x; rewrite hom_of_linearE mul1r.
move=> e he.
have hD : 0 < C+1 by apply: lt_le_trans ltr01 _; rewrite lerDr.
exists (Num.min 1 (e/(C+1))); split; first by rewrite lt_min ltr01 divr_gt0.
move=> x _; rewrite lt_min=> /andP [hx1 hx].
have hx0 := real_seminorm_nonnegative hN.1 x.
rewrite add0r hom_of_linearE (norm_algebra_exponential_zero hE).
apply: le_trans (hRem x (ltW hx1)) _.
have hSmall : (C+1) * N x <= e by move: hx; rewrite ltr_pdivlMr // mulrC; exact: ltW.
have hC1 : C <= C+1 by rewrite lerDl.
have hCX := ler_wpM2r hx0 hC1.
rewrite expr2 mulrA.
exact (ler_wpM2r hx0 (le_trans hCX hSmall)).
Qed.
End ExponentialDifferential.
