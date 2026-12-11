(** Allard (1972), proof of 6.4, pp. 458–459. The
    open-set mass bounds give a weakly compact envelope
    by 2.6(2)(a). A cluster point in that envelope is a
    weak limit of a sequence from the constrained class,
    using the weak metric on Radon measures. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  cardinality reals ereal topology normedtype sequences.
From Allard Require Import AllardRadonMeasures AllardWeakTopology AllardWeakMetric AllardCountableDense.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakSequentialClosure.
Variables (R : realType) (X : metricType R) (D : set X).
Local Notation W := (allard_weak_space R X).
Variables (G : set (set X)) (B : set X -> R).
Local Notation envelope := [set mu : W | is_allard_radon_measure mu /\
  forall O, G O -> (mu O <= (B O)%:E)%E].
Variable S : set W.

Theorem allard_6_4_compact_of_sequential_closure :
  countable D -> dense D -> locally_compact [set: X] ->
  (forall O, G O -> open O) -> [set: X] `<=` \bigcup_(O in G) O ->
  (forall O, G O -> 0 <= B O) -> S `<=` envelope ->
  (forall (V_ : nat -> W) (V : W), (forall i, S (V_ i)) -> envelope V ->
    V_ @ \oo --> V -> S V) -> compact S.
Proof.
move=> count_D dense_D locally_compact open_G cover_G B0 S_envelope closed_S.
have compact_envelope := @allard_2_6_2_a R X D count_D dense_D locally_compact G B open_G cover_G B0.
have [l [A [d [A_K d_A l01 approximates dense_family]]]] :=
  @new_countable_dense_enumeration R X D count_D dense_D locally_compact.
have [_ _ metric_neighbourhood _] := @new_weak_metric R X D count_D dense_D locally_compact
  l A d A_K d_A l01 approximates dense_family G B envelope open_G cover_G B0 erefl.
pose rho := @allard_weak_metric R X d.
move=> F proper_F F_S.
have F_envelope : F envelope.
  exact: (@filterS _ F (@filter_filter _ F proper_F) _ _ S_envelope F_S).
have [mu [mu_members cluster_mu]] := compact_envelope F proper_F F_envelope.
have choose i : exists V : W, S V /\ rho mu V < allard_tent_radius R i.
  have radius0 : 0 < allard_tent_radius R i by rewrite /allard_tent_radius invr_gt0 ltr0n.
  pose near := [set V : W | rho mu V < allard_tent_radius R i].
  have rhs : exists2 e, 0 < e & forall V, envelope V -> rho mu V < e -> near V.
    by exists (allard_tent_radius R i).
  have [O O_mu in_near] := (metric_neighbourhood mu near mu_members).2 rhs.
  have [V [in_S in_O]] := cluster_mu S O F_S O_mu.
  by exists V; split=> //; exact: in_near V (conj (S_envelope V in_S) in_O).
have [V_ selects] := choice choose.
have converges : V_ @ \oo --> mu.
  move=> O O_mu.
  have lhs : exists2 O' : set W, nbhs mu O' & envelope `&` O' `<=` O.
    by exists O=> // V [_ V_O].
  have [e e0 in_O] := (metric_neighbourhood mu O mu_members).1 lhs.
  have [i0 i0_small] := allard_tent_radius_small e0.
  apply: (filterS _ (nbhs_infty_ge i0))=> i ge_i.
  apply: in_O (S_envelope _ (selects i).1) _.
  apply: lt_le_trans (selects i).2 _.
  apply: le_trans i0_small; rewrite /allard_tent_radius lef_pV2 ?posrE ?ltr0n //.
  by rewrite ler_nat ltnS.
by exists mu; split=> //; exact: (closed_S V_ mu (fun i => (selects i).1) mu_members converges).
Qed.

End WeakSequentialClosure.
