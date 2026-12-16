(** OpenAI (2026), Lemma 2.7. Permutations matching two lists
    count coincident heights with their multiplicities. *)
From mathcomp Require Import all_boot all_order all_algebra all_fingroup
  boolp classical_sets functions reals ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities Hom.
From OpenAI2026aer Require Import NormalList.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ListMatching.
Variables (R : realType) (k : nat).
Local Notation E := (R_n R k).
Local Notation H := (Hom E R^o).
Local Notation hB := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hB).
Variable Q : nat.
Local Notation listQ := ('I_Q -> E)%type.

(** Source for [aer_matches]: blueprint lt:new-working-chart
    and lt:config. The bound holds simultaneously for all entries. *)
Definition aer_matches (a b : listQ) (e : R) :=
  exists p : 'S_Q, forall j, N (a j-b (p j)) <= e.

(** Source for [aer_matches_refl]: blueprint lt:config.
    Match a list to itself, also when the energy is zero. *)
Lemma aer_matches_refl (a : listQ) : aer_matches a a 0.
Proof. by exists 1%g=> j; rewrite perm1 subrr inner_norm0. Qed.

(** Source for [aer_matches_sym]: blueprint lt:config.
    Use the inverse permutation to interchange the lists. *)
Lemma aer_matches_sym (a b : listQ) (e : R) :
  aer_matches a b e -> aer_matches b a e.
Proof.
move=> [p good]; exists (p^-1)%g=> j.
by have := good (p^-1%g j); rewrite permKV -[b j - _]opprB inner_normN.
Qed.

(** Source for [aer_matches_mono]: blueprint lt:config,
    agreement with a finer majority selection at the root. *)
Lemma aer_matches_mono (a b : listQ) (e f : R) :
  aer_matches a b e -> e <= f -> aer_matches a b f.
Proof. by move=> [p good] ef; exists p=> j; exact: le_trans (good j) ef. Qed.

(** Source for [aer_matches_comp]: blueprint lt:config,
    matching across the overlap by one common fibre. *)
Lemma aer_matches_comp (a b c : listQ) (e f : R) :
  aer_matches a b e -> aer_matches b c f -> aer_matches a c (e+f).
Proof.
move=> [p first] [q second]; exists (p*q)%g=> j.
have h := inner_norm_triangle hB (a j-b (p j)) (b (p j)-c (q (p j))).
rewrite addrA subrK in h; rewrite permM.
exact (le_trans h (lerD (first j) (second (p j)))).
Qed.

(** Source for [aer_list_distance_match]: blueprint lt:config,
    before eq:lt:increment-two. Use the same point in both
    distance functions. *)
Lemma aer_list_distance_match (qp : (0 < Q)%N) (a b : listQ) (e : R) (x : E) :
  aer_matches a b e -> aer_list_distance qp b x <= aer_list_distance qp a x+e.
Proof.
move=> [p good].
have [i [eq _]] := aer_list_nearest qp a x.
have [j [_ bd]] := aer_list_nearest qp b x.
have h := inner_norm_triangle hB (x-a i) (a i-b (p i)).
rewrite addrA subrK in h; rewrite eq.
exact (le_trans (bd (p i)) (le_trans h (lerD (lexx _) (good i)))).
Qed.
End ListMatching.
