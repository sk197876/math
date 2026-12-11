(** Gilbarg and Trudinger (2001), Problem 5.4, as used in Lemma
    7.24, p. 169. Bounded linear evaluations are compact in the
    product topology on their scalar test values. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals topology normedtype lra.
From Federer Require Import DaniellSpaceCompactness FunctionLatticeSeminormUP.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactEvaluations.
Variables (R : realType) (X : choiceType).
Local Notation P := (prod_topology (fun _ : X -> R => R)).
Variable L : set (X -> R).
Variable B : (X -> R) -> R.

Definition gt_5_4_bounded_linear_evaluations : set P :=
  [set A | is_linear_functional_on_functions L A /\ forall f, `|A f| <= B f].
Local Notation Q := gt_5_4_bounded_linear_evaluations.

Theorem gt_5_4_bounded_linear_evaluations_compact : compact Q.
Proof.
have hClosed : closed Q.
  move=> A hA.
  have hLe (s : seq (R*(X -> R))) b :
      (forall C : P, Q C -> \sum_(u <- s) u.1*C u.2 <= b) ->
      \sum_(u <- s) u.1*A u.2 <= b.
    exact: product_closure_linear_le hA.
  split.
  - split.
    + move=> f g hf hg.
      pose s : seq (R*(X -> R)) := [:: (1, (fun x => f x+g x)); (-1,f); (-1,g)].
      pose t : seq (R*(X -> R)) := [:: (-1, (fun x => f x+g x)); (1,f); (1,g)].
      have hs : \sum_(u <- s) u.1*A u.2 <= 0.
        apply: hLe=> C [hC _].
        rewrite /s !big_cons big_nil /= (hC.1 f g hf hg); nra.
      have ht : \sum_(u <- t) u.1*A u.2 <= 0.
        apply: hLe=> C [hC _].
        rewrite /t !big_cons big_nil /= (hC.1 f g hf hg); nra.
      rewrite /s /t !big_cons big_nil /= in hs ht; nra.
    move=> c f hf.
    pose s : seq (R*(X -> R)) := [:: (1, (fun x => c*f x)); (-c,f)].
    pose t : seq (R*(X -> R)) := [:: (-1, (fun x => c*f x)); (c,f)].
    have hs : \sum_(u <- s) u.1*A u.2 <= 0.
      apply: hLe=> C [hC _].
      rewrite /s !big_cons big_nil /= (hC.2 c f hf); nra.
    have ht : \sum_(u <- t) u.1*A u.2 <= 0.
      apply: hLe=> C [hC _].
      rewrite /t !big_cons big_nil /= (hC.2 c f hf); nra.
    rewrite /s /t !big_cons big_nil /= in hs ht; nra.
  move=> f.
  have hU : \sum_(u <- [:: ((1:R),f)]) u.1*A u.2 <= B f.
    apply: hLe=> C [_ /(_ f) hC].
    by rewrite big_cons big_nil /= mul1r addr0; exact: le_trans (ler_norm _) hC.
  have hL : \sum_(u <- [:: ((-1:R),f)]) u.1*A u.2 <= B f.
    apply: hLe=> C [_ /(_ f) hC].
    rewrite big_cons big_nil /= mulN1r addr0.
    by apply: le_trans (ler_norm _) _; rewrite normrN.
  rewrite big_cons big_nil /= mul1r addr0 in hU.
  rewrite big_cons big_nil /= mulN1r addr0 in hL.
  by rewrite ler_norml; apply/andP; split=> //; rewrite lerNl.
pose C : set P := [set A | forall f, `[ -B f, B f ]%classic (A f)].
have hCompact : compact C.
  apply: (@tychonoff (X -> R) (fun _ => R) (fun f => `[ -B f, B f ]%classic)).
  move=> f; exact: segment_compact.
have hSub : Q `<=` C.
  move=> A [_ hA] f.
  change (is_true (A f \in `[ -B f, B f ])).
  by rewrite in_itv /= -ler_norml; exact: hA.
exact: (@subclosed_compact P Q C hClosed hCompact hSub).
Qed.
End CompactEvaluations.
