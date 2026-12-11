(** Federer (1969), 5.4.11, p. 633. The actual exponential series
    in a complete submultiplicatively normed algebra. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology.
From Federer Require Import AlgebraUP AlgebraPowers DividedBinomial RealNormUP
  NormMetric CompleteMetricUP NormAlgebraPowers NormGeometricSeriesUniform
  NormSequenceLimitUnique.
From Federer Require Import FactorialSeriesGeometricBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ExponentialSeries.
Variables (R : realType) (A : algebra R) (N : A -> R) (hN : is_real_norm N).
Hypotheses (hM : forall x y, N (alg_mul A x y) <= N x * N y)
  (hC : is_complete_metric_space (real_norm_metric_space hN)).
Local Notation T := (real_norm_metric_space hN).

(** Source for [norm_algebra_exponential_partial]:
    5.4.11, p. 633. The opening formula for exp. This definition gives its
    finite prefixes in a normed algebra. *)
Definition norm_algebra_exponential_partial (x : A) (n : nat) :=
  \sum_(j < n) divided_power x j.

(** Source for [norm_algebra_divided_power_bound]:
    5.4.11, p. 633. The bound by the scalar exponential in the opening
    paragraph. This supporting lemma bounds each factorial term by the
    corresponding scalar term times the norm of the unit. *)
Lemma norm_algebra_divided_power_bound (x : A) (s : R) n :
  0 <= s -> N x <= s ->
  N (divided_power x n) <= (s^+n / (n`!)%:R) * N (alg_one A).
Proof.
move=> hs hx.
have hp := @norm_algebra_power_bound R A N hN hM x s hs hx n.
have hf : 0 <= ((n`!)%:R:R)^-1 by rewrite invr_ge0 ler0n.
rewrite /divided_power (real_seminorm_scale hN.1) (ger0_norm hf).
by move: (ler_wpM2l hf hp); rewrite mulrA [((n`!)%:R:R)^-1 * s^+n]mulrC.
Qed.

(** Source for [norm_algebra_exponential_series_exists]:
    5.4.11, p. 633. The opening formula for exp. This construction
    establishes convergence to actual endomorphisms and uniform
    convergence on bounded balls in a complete submultiplicatively normed
    algebra. *)
Theorem norm_algebra_exponential_series_exists :
  exists E : A -> A,
    (forall x, (fun n => (norm_algebra_exponential_partial x n : T)) @ \oo --> (E x : T)) /\
    forall s, 0 <= s -> forall e, 0 < e -> exists j : nat,
      forall n, (j <= n)%N -> forall x, N x <= s ->
        N (norm_algebra_exponential_partial x n - E x) < e.
Proof.
have hSeries s : 0 <= s -> exists G : A -> A,
    (forall x, N x <= s ->
      (fun n => (norm_algebra_exponential_partial x n : T)) @ \oo --> (G x : T)) /\
    forall e, 0 < e -> exists j : nat,
      forall n, (j <= n)%N -> forall x, N x <= s ->
        N (norm_algebra_exponential_partial x n - G x) < e.
  move=> hs.
  have [C [hC0 hMajor]] := factorial_series_geometric_bound hs.
  pose u := N (alg_one A).
  have hu : 0 <= u := real_seminorm_nonnegative hN.1 _.
  pose q := (1/2:R).
  have hq : 0 < q < 1.
    apply/andP; split; rewrite /q; first by rewrite divr_gt0 ?ltr0n.
    by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
  have hTerm n x : N x <= s -> N (divided_power x n) <= (1/2)^+n * (C*u).
    move=> hx.
    rewrite mulrA.
    exact (le_trans (norm_algebra_divided_power_bound n hs hx)
      (ler_wpM2r hu (hMajor n))).
  have hInc n x : N x <= s ->
      N (norm_algebra_exponential_partial x n.+1 - norm_algebra_exponential_partial x n)
        <= (1/2)^+n * (C*u).
    move=> hx.
    rewrite /norm_algebra_exponential_partial big_ord_recr /= addrC addrK.
    exact (hTerm n x hx).
  have [G [hG [_ hUniform]]] := @norm_geometric_series_uniform_limit R A A N hN hC
    (fun x => N x <= s) (fun n x => norm_algebra_exponential_partial x n)
    (1/2) (C*u) hq (mulr_ge0 hC0 hu) hInc.
  by exists G.
have hPoint x : exists z : A, (fun n => (norm_algebra_exponential_partial x n : T)) @ \oo --> (z : T).
  have [G [hG _]] := hSeries (N x) (real_seminorm_nonnegative hN.1 x).
  exists (G x); exact (hG x (lexx _)).
have [E hE] := choice hPoint.
exists E; split; first exact hE.
move=> s hs.
have [G [hG hUniform]] := hSeries s hs.
have hEq x (hx : N x <= s) : G x=E x.
  apply: (@cvg_unique T (@metric_hausdorff R T)
    ((fun n => (norm_algebra_exponential_partial x n : T)) @ \oo) _ (G x) (E x)).
  - exact (hG x hx).
  - exact (hE x).
move=> e he.
have [j hj] := hUniform e he.
exists j=> n hn x hx.
rewrite -(hEq x hx); exact (hj n hn x hx).
Qed.
End ExponentialSeries.
