(** Giusti (2003), section 3.4, Theorem 3.12. At each application
    of the first-order Sobolev estimate one loses one derivative and
    gains one exponent. Use a common bound for the finitely many
    coordinate derivatives on each successive concentric domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  NormDifferentialUP SymmetricMultiIndices TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryMultiindexSuccessor.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevFiniteEmbeddingIteration.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Variables (U : nat -> set E) (mu : nat -> set E -> \bar R) (p C : nat -> R) (k l : nat).
Hypothesis hU : forall j x, U j x -> norm_domain_interior NX (U j) x.
Local Notation L j f := (total_scalar_lp (mu j) (p j)%:E f).
Local Notation N j f := (finite_total_scalar_lp_norm (mu j) (p j)%:E f).
Local Notation d i := (gt_one_coordinate_multiindex i).
Local Notation next a i := (giusti_10_22_successor_multiindex a i).
Variable F : forall q, symmetric_indices m q -> X -> R.
Hypotheses
  (hC : forall j, 0 <= C j)
  (hWeak : forall j q (a : symmetric_indices m q) i, (q < k)%N ->
    has_weak_derivative (@hU j) (d i) (@F q a) (@F q.+1 (next a i)))
  (hEmbed : forall j, (j < l)%N -> forall (u : X -> R) (w : 'I_m -> X -> R) b,
    L j u -> N j u <= b ->
    (forall i, L j (w i) /\ N j (w i) <= b /\ has_weak_derivative (@hU j) (d i) u (w i)) ->
    L j.+1 u /\ N j.+1 u <= C j*b).

Fixpoint giusti_3_12_iteration_factor (j : nat) : R :=
  if j is i.+1 then C i*giusti_3_12_iteration_factor i else 1.

Lemma giusti_3_12_iteration_factor_nonnegative j :
  0 <= giusti_3_12_iteration_factor j.
Proof.
elim: j=> [|j ih]; first exact: ler01.
exact: (mulr_ge0 (hC j) ih).
Qed.

Theorem giusti_3_12_finite_embedding_iteration b :
  (forall q (a : symmetric_indices m q), (q <= k)%N -> L 0%N (@F q a) /\ N 0%N (@F q a) <= b) ->
  forall j q (a : symmetric_indices m q), (j <= l)%N -> (q+j <= k)%N ->
    L j (@F q a) /\ N j (@F q a) <= giusti_3_12_iteration_factor j*b.
Proof.
move=> hb j; elim: j=> [|j ih] q a hj hq.
- by rewrite /= mul1r; apply: hb; move: hq; rewrite addn0.
have hj0 : (j <= l)%N := ltnW hj.
have hq0 : (q+j <= k)%N by apply: leq_trans hq; rewrite leq_add2l.
have hqk : (q < k)%N.
  apply: leq_trans hq.
  by rewrite addnS ltnS leq_addr.
have hqi : (q.+1+j <= k)%N by rewrite addSn -addnS.
have [hF hB] := @ih q a hj0 hq0.
have h := @hEmbed j hj (@F q a) (fun i => @F q.+1 (next a i))
  (giusti_3_12_iteration_factor j*b) hF hB
  (fun i => let hI := @ih q.+1 (next a i) hj0 hqi in
    conj hI.1 (conj hI.2 (@hWeak j q a i hqk))).
by rewrite /= -mulrA.
Qed.
End SobolevFiniteEmbeddingIteration.
