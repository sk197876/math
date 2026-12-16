(** OpenAI (2026), Lemma 2.5. Recover one linear functional
    for each coordinate of a test and its differential. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring lra.
From Federer Require Import RealNormUP PartialLinearMap HahnBanach TensorUP Hom.
From OpenAI2026aer Require Import TestCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestExtension.
Variables (R : realType) (W : lmodType R) (I : finType).
Local Notation T := (GRing.Lmodule.clone R (I -> W) _).
Variables (N : W -> R) (E : R).
Hypotheses (hn : is_real_seminorm N) (en : 0 <= E).
Local Notation norm := (@aer_test_sum R W I N).

(** Source for [aer_test_seminorm]: blueprint lt:scalar
    and Federer (1969), 2.4.12, p. 86. *)
Lemma aer_test_seminorm : is_real_seminorm (fun u : T => E * norm u).
Proof.
constructor.
- move=> u; apply: (mulr_ge0 en).
  by apply: sumr_ge0=> i _; exact (real_seminorm_nonnegative hn _).
- move=> c u; rewrite mulrCA; congr (_ * _).
  rewrite /aer_test_sum mulr_sumr; apply: eq_bigr=> i _.
  exact (real_seminorm_scale hn c (u i)).
move=> u v; rewrite -mulrDr; apply: (ler_wpM2l en).
rewrite /aer_test_sum -big_split /=.
apply: ler_sum=> i _; exact (real_seminorm_triangle hn (u i) (v i)).
Qed.

(** Source for [aer_test_extension]: blueprint eq:lt:gradient-equation.
    Apply Federer (1969), 2.4.12, p. 86, on the finite product.
    Then restrict to each coordinate. *)
Theorem aer_test_extension (G : T -> R^o -> Prop) :
  linear_graph G -> (forall u z, G u z -> z <= E * norm u) ->
  exists L : I -> {linear W -> R^o},
    (forall i w, L i w <= E * N w) /\
    forall u z, G u z -> z = \sum_i L i (u i).
Proof.
move=> graph bd.
have [F [agree bound]] := seminorm_hahn_banach aer_test_seminorm graph bd.
pose ins i := @HomMap R W T (@aer_test_coordinate R W I i)
  (asboolT (@aer_test_coordinate_linear R W I i)).
exists (fun i => linear_comp F (hom_as_linear (ins i))); split.
- move=> i w; change (F (aer_test_coordinate i w) <= E * N w).
  by have h := bound (aer_test_coordinate i w); rewrite (aer_test_sum_one hn) in h.
move=> u z gu; rewrite -(agree u z gu).
by rewrite -{1}(aer_test_coordinates_sum u) linear_sum.
Qed.
End TestExtension.
