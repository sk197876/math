(** Allard (1972), proof of Lemma 6.3, p. 459.
    A strict bound below the integer nu for the densities of
    any nu points excludes a fibre of that cardinality. The
    full fibre then has total density at most nu-1. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality reals constructive_ereal.
From Federer Require Import NonnegativeSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessFibreCount.
Variables (R : realType) (X : choiceType) (nu : nat).
Variable S : set X.
Variable density : X -> nat.

Local Lemma allard_finite_fibre_take (A : {fset X}) : (nu <= #|` A|)%N ->
  exists B : {fset X}, [set` B] `<=` [set` A] /\ #|` B| = nu.
Proof.
move=> enough.
pose l := take nu (enum_fset A).
pose B := seq_fset tt l.
exists B; split.
  move=> x; change (x \in B -> x \in A).
  by rewrite /B seq_fsetE; exact: mem_take.
have l_unique : uniq l := take_uniq _ (fset_uniq A).
have e : perm_eq (enum_fset B) l.
  apply: uniq_perm; [exact: fset_uniq | exact: l_unique | ].
  by move=> x; rewrite /B seq_fsetE.
have card_l := perm_size e.
have size_l : size l = nu := size_takel enough.
exact: eq_trans card_l size_l.
Qed.

(** The output is the sum over the actual fibre. The finite-subset
    bound comes from Allard 6.2 in the proof of 6.3. *)
Theorem allard_6_3_fibre_count :
  (forall x, S x -> (0 < density x)%N) ->
  (forall F : {fset X}, [set` F] `<=` S -> (#|` F| <= nu)%N ->
    (\sum_(x <- F) density x < nu)%N) ->
  finite_set S /\ (#|` fset_set S| < nu)%N /\
  (nonnegative_sum S (fun x => ((density x)%:R : R)%:E) <= (nu.-1%:R : R)%:E)%E.
Proof.
move=> positive strict_sum.
have excludes F : [set` F] `<=` S -> (nu <= #|` F|)%N -> False.
  move=> FS enough; have [B [BF B_count]] := allard_finite_fibre_take enough.
  have BS := subset_trans BF FS.
  have lower : (nu <= \sum_(x <- B) density x)%N.
    rewrite -B_count -(sum1_size (enum_fset B)) !big_seq.
    apply: leq_sum=> x hx.
    exact: positive _ (BS x hx).
  have upper := strict_sum B BS (ltac:(by rewrite B_count)).
  by move: (leq_ltn_trans lower upper); rewrite ltnn.
have finite_S : finite_set S.
  apply: contrapT=> /(infinite_set_fset nu) [F FS enough].
  exact: excludes FS enough.
have F_E := fset_setK finite_S.
have FS : [set` fset_set S] `<=` S by rewrite F_E.
have small : (#|` fset_set S| < nu)%N.
  rewrite ltnNge; apply/negP; exact: excludes FS.
split; first exact: finite_S.
split; first exact: small.
rewrite -{1}F_E nonnegative_sum_finite; last by move=> x _; rewrite lee_fin ler0n.
rewrite sumEFin -natr_sum lee_fin ler_nat.
have h := strict_sum _ FS (ltnW small).
by rewrite -ltnS (ltn_predK h).
Qed.

End CompactnessFibreCount.
