(** Giusti (2003), Theorem 10.5, p. 354. A bounded family of
    tangential cutoff quotients that are limits of compact tests
    has a weak cluster point with the same approximation property. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import ModuleQuotient InnerProductUP InnerMetric InnerNorm InnerNormTopologyAdapters
  HilbertFormCompactness RealNormUP NormMetric HilbertSpaceUP ExtendedRealOrderLimit RealErrorOrderLimit.
From Giusti2003 Require Import HilbertGradientClosure DirichletGradientApproximationSequence.
From Giusti2003 Require Import BoundaryTangentialWeakClosure BoundaryHilbertWeakCluster.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTangentialTraceLimit.
Variables (R : realType) (V E : lmodType R).
Variable B : V -> V -> R.
Hypotheses (hB : is_inner_product B) (hH : is_hilbert_space hB).
Variable G : {linear E -> V}.
Local Notation W := (@giusti_gradient_closure R V E B hB G).
Local Notation N := (inner_norm hB).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation T := (inner_metric_space hB).
Local Notation S := (real_norm_metric_space (inner_norm_real_norm hB)).

Lemma giusti_10_5_norm_limit_in_test_closure (v : V) (theta : nat -> E) :
  Lim (fun j => N (G (theta j)-v)) -> W v.
Proof.
move=> hLim.
rewrite /giusti_gradient_closure /= closureEnbhs=> A D hA hD.
have [epsilon he hBall] := (nbhs_ballP (v : S) D).1 hD.
have [j hj] := @extended_finite_order_limit_error R (fun j => N (G (theta j)-v)) 0 epsilon hLim he.
exists (G (theta j)); split; first by apply: hA; exists (theta j).
apply: hBall.
rewrite ballEmdist /= real_norm_metric_distanceE -opprB inner_normN.
by have h := hj _ (leqnn j); rewrite subr0 (ger0_norm (inner_norm_nonnegative hB _)) in h.
Qed.

Theorem giusti_10_5_tangential_trace_cluster (q : nat -> V) C :
  0 <= C -> (forall j, W (q j) /\ N (q j) <= C) ->
  exists w (phi : nat -> E), N w <= C /\ Lim (fun j => N (G (phi j)-w)) /\
    forall (j0 : nat) (tests : seq V) (epsilon : R), 0 < epsilon ->
      exists j, (j0 <= j)%N /\ forall y, y \in tests -> `|B y (q j)-B y w| < epsilon.
Proof.
move=> hC hq.
have [w [hW hCl]] := @giusti_10_5_hilbert_bounded_weak_cluster R V B hB hH q C hC (fun j => (hq j).2).
have hClosed : closed (W : set T).
  apply: (@inner_norm_closedP R V B hB W).2.
  rewrite /giusti_gradient_closure /=.
  exact: (@closed_closure S _).
have hIn : W w.
  apply: (@giusti_10_5_weak_cluster_closed_test_space R V B hB hH W hClosed q w (fun j => (hq j).1)).
  move=> y epsilon he.
  have [j [_ hJ]] := hCl 0%N [:: y] epsilon he.
  have hy : y \in [:: y] by rewrite in_cons eqxx.
  by exists j; exact: (@hJ y hy).
have [phi hPhi] := @giusti_10_15_dirichlet_gradient_sequence R V E B hB G w hIn.
by exists w,phi; split=> //; split.
Qed.
End BoundaryTangentialTraceLimit.
