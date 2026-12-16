(** OpenAI (2026), Lemma 7.2. A cell with two bounds. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitCounts.
Variable R : realType.

(** Source for [aer_failure_split_counts]: blueprint ce:failed,
    after eq:ce:limits. The sum of the energies has a bounded
    overlap factor. The uniform upper bound for the second
    moment controls the cells on which the energy is high. *)
Theorem aer_failure_split_counts (v C A : R) :
    0 < v -> 0 < C -> 0 < A ->
    exists H, 0 < H /\ forall (k : nat) (q t r l : R) (X Y : 'I_k -> R),
      0 < q -> 0 < t -> 0 < r -> 0 < l -> k%:R*r <= l ->
      v*q*t* l <= \sum_i X i -> \sum_i Y i <= A*q* l ->
      (forall i, X i <= C*q*t*r) -> (forall i, 0 <= Y i) ->
      exists i, v/4*q*t*r <= X i /\ Y i <= H*q*r.
Proof.
move=> vp cp ap.
pose M := v/4/A.
have mp : 0 < M by rewrite /M !divr_gt0 ?ltr0n.
pose H := C/M.
have hp : 0 < H by rewrite /H divr_gt0.
have pay : M*H = C by rewrite /H mulrC divfK ?lt0r_neq0.
have weight : M*A = v/4 by rewrite /M divfK ?lt0r_neq0.
exists H; split=> // k q t r l X Y qp tp rp lp count low high bound nn.
have c0 : 0 < v/4*q*t*r by rewrite !mulr_gt0 ?divr_gt0 ?ltr0n.
have m0 := mulr_gt0 mp tp.
apply: contrapT=> no.
have each i : X i <= v/4*q*t*r+M*t*Y i.
  case: (leP (v/4*q*t*r) (X i))=> ok; last first.
  - by apply: le_trans (ltW ok) _; rewrite lerDl (mulr_ge0 (ltW m0) (nn i)).
  have big : H*q*r <= Y i.
    case: (leP (Y i) (H*q*r))=> small; last exact (ltW small).
    by exfalso; apply: no; exists i.
  apply: le_trans (bound i) _.
  have same : C*q*t*r = M*t*(H*q*r) by rewrite -pay; ring.
  rewrite same; apply: le_trans (ler_wpM2l (ltW m0) big) _.
  by rewrite lerDr ltW.
have sum : \sum_i X i <= \sum_i (v/4*q*t*r+M*t*Y i).
  by apply: ler_sum=> i _; exact (each i).
have total := le_trans low sum.
rewrite big_split /= in total.
have first : (\sum_(i : 'I_k) v/4*q*t*r) <= v/4*q*t* l.
  rewrite sumr_const card_ord.
  have eqn : (v/4*q*t*r) *+ k = v/4*q*t*(k%:R*r).
    by rewrite [k%:R*r]mulrC mulrA mulr_natr.
  rewrite eqn.
  by apply: ler_wpM2l count; rewrite !mulr_ge0 ?divr_ge0 ?ler0n ?ltW.
have second : \sum_i (M*t*Y i) <= v/4*q*t* l.
  rewrite -mulr_sumr.
  apply: le_trans (ler_wpM2l (ltW m0) high) _.
  by rewrite -weight le_eqVlt; apply/orP; left; apply/eqP; ring.
have small := le_trans total (lerD first second).
have pos : 0 < v*q*t* l by rewrite !mulr_gt0.
have eqn : v/4*q*t* l = v*q*t* l/4 by field.
by rewrite eqn in small; lra.
Qed.
End FailureSplitCounts.
