(** OpenAI (2026), Lemma 4.1. A uniform convergence criterion
    for the partial sums defining the periodised heat kernel. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve FlatChainsModNuRealLimits
  ArchimedeanReciprocal.
From OpenAI2026aer Require Import InwardCalculus.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Series.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

(** Source for [aer_contact_limit]: blueprint ct:new-periodised.
    Real convergence in the epsilon formulation. *)
Definition aer_contact_limit (u : nat -> R) (l : R) :=
  forall e, 0 < e -> exists N : nat, forall i, (N <= i)%N -> `|u i-l| < e.

(** Source for [aer_contact_limit_bound]: blueprint ct:new-periodised.
    An eventual closed interval bound passes to the limit. *)
Lemma aer_contact_limit_bound u l (a b : R) :
    aer_contact_limit u l ->
    (exists N, forall i, (N <= i)%N -> a <= u i <= b) ->
    a <= l <= b.
Proof.
move=> conv [n bound].
apply/andP; split; rewrite leNgt; apply/negP=> gap.
- have [k close] := conv (a-l) (ltac:(by rewrite subr_gt0)).
  have [lo _] := andP (bound _ (leq_maxl n k)).
  have hi := le_lt_trans (ler_norm _) (close _ (leq_maxr n k)); by lra.
- have [k close] := conv (l-b) (ltac:(by rewrite subr_gt0)).
  have [_ hi] := andP (bound _ (leq_maxl n k)).
  have le := close _ (leq_maxr n k); rewrite distrC in le.
  have lo := le_lt_trans (ler_norm _) le; by lra.
Qed.

Variable X : Type.
Variable u : nat -> X -> R.

(** Source for [aer_contact_uniform]: blueprint ct:new-periodised.
    Uniform convergence on a specified set. *)
Definition aer_contact_uniform (K : set X) (f : X -> R) :=
  forall e, 0 < e -> exists N : nat, forall i, (N <= i)%N ->
    forall x, K x -> `|u i x - f x| < e.

(** Source for [aer_contact_tail]: blueprint ct:new-periodised.
    The differences of reciprocal integers give a summable
    majorant with an explicit tail bound. *)
Definition aer_contact_tail (K : set X) :=
  exists (b : R) (N : nat), 0 < b /\ forall n, (N <= n)%N ->
    forall x, K x ->
      `|u n.+1 x-u n x| <= b / n.+1%:R - b / n.+2%:R.

(** Source for [aer_contact_tail_cauchy]: blueprint ct:new-periodised.
    Summing the consecutive differences gives a uniform
    Cauchy estimate on K. *)
Theorem aer_contact_tail_cauchy K :
    aer_contact_tail K ->
    forall e, 0 < e -> exists N : nat, forall i j,
      (N <= i)%N -> (N <= j)%N -> forall x, K x -> `|u i x-u j x| < e.
Proof.
move=> [b [N [bp step]]] e ep.
have [k hk] := real_reciprocal_below (divr_gt0 ep bp).
pose L := maxn N k.
have ahead n m : (L <= n)%N -> (n <= m)%N ->
    forall x, K x -> `|u m x-u n x| < e.
  move=> ln nm x hx.
  have tail j :
      `|u (n+j)%N x-u n x| <= b/n.+1%:R-b/(n+j)%N.+1%:R.
    elim: j=> [|j ih]; first by rewrite addn0 !subrr normr0.
    rewrite addnS.
    have ij := leq_trans (leq_trans (leq_maxl N k) ln) (leq_addr j n).
    have hi := step _ ij x hx.
    apply: le_trans (ler_distD (u (n+j)%N x) _ _) _.
    apply: le_trans (lerD hi ih) _.
    have tel (a r c : R) : a - r + (c - a) = c - r by ring.
    by rewrite tel.
  have h := tail (m-n)%N; rewrite subnKC // in h.
  have nn : 0 <= b / m.+1%:R by rewrite divr_ge0 ?ler0n ?ltW.
  have kn := leq_trans (leq_maxr N k) ln.
  have cmp : (n.+1%:R : R)^-1 <= k.+1%:R^-1.
    by rewrite lef_pV2 ?posrE ?ltr0n // ler_nat.
  have small := le_lt_trans cmp hk.
  rewrite (@ltr_pdivlMr R b n.+1%:R^-1 e bp) mulrC in small.
  apply: le_lt_trans (le_trans h _) small.
  by rewrite lerBlDr lerDl.
exists L=> i j li lj x hx; case: (leqP i j)=> ij.
- by rewrite distrC; exact: ahead i j li ij x hx.
- exact: ahead j i lj (ltnW ij) x hx.
Qed.

(** Source for [aer_contact_tail_limit]: blueprint ct:new-periodised.
    A cover by sets with uniform estimates gives a single
    real limit, with uniform convergence on every such set. *)
Theorem aer_contact_tail_limit :
    (forall x, exists K, K x /\ aer_contact_tail K) ->
    exists f, (forall x, aer_contact_limit (fun i => u i x) (f x)) /\
      forall K, aer_contact_tail K -> aer_contact_uniform K f.
Proof.
move=> cover.
have each x : exists l, aer_contact_limit (fun i => u i x) l.
  have [K [hx tail]] := cover x.
  apply: (@nu_real_cauchy_limit R (fun i => u i x))=> e ep.
  have [N cn] := aer_contact_tail_cauchy tail ep.
  by exists N=> i j hi hj; exact: cn i j hi hj x hx.
have [f cv] := choice each.
exists f; split=> // K tail e ep.
have half : 0 < e / 2 by rewrite divr_gt0.
have [N cauchy] := aer_contact_tail_cauchy tail half.
exists N=> i hi x hx.
have [M close] := cv x (e/2) half.
pose j := maxn N M.
have dist := cauchy i j hi (leq_maxl _ _) x hx.
have far := close j (leq_maxr _ _).
apply: le_lt_trans (ler_distD (u j x) _ _) _; by lra.
Qed.
End Series.
