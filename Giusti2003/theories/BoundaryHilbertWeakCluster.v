(** Giusti (2003), Theorem 10.5, p. 354. A bounded family of
    cutoff difference quotients has a common weak cluster point
    for its finitely many value and gradient coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import TensorUP Bilinear Hom InnerProductUP InnerNorm InnerNormInequalities
  HilbertSpaceUP BoundedLinearProductCompact DaniellSpaceCompactness.
From Giusti2003 Require Import CoerciveWeakSolution.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHilbertWeakCluster.
Variables (R : realType) (V : lmodType R).
Variable B : V -> V -> R.
Hypotheses (hB : is_inner_product B) (hH : is_hilbert_space hB).
Local Notation N := (inner_norm hB).
Local Notation P := (prod_topology (fun _ : V => R)).

Theorem giusti_10_5_hilbert_bounded_weak_cluster (u : nat -> V) (C : R) :
  0 <= C -> (forall j, N (u j) <= C) ->
  exists w : V, N w <= C /\ forall (j0 : nat) (tests : seq V) (epsilon : R), 0 < epsilon ->
    exists j, (j0 <= j)%N /\ forall y, y \in tests -> `|B y (u j)-B y w| < epsilon.
Proof.
move=> hC hu.
pose values (j : nat) : P := fun y => B y (u j).
pose K := @bounded_linear_product_set R V (fun y => C*N y).
have hValues j : K (values j).
  split; first exact: (inner_bilinear hB).1 _.
  move=> y; rewrite /values.
  apply: le_trans (inner_cauchy_upper hB y (u j)) _.
  rewrite [C*N y]mulrC; exact: (@ler_wpM2l R (N y) (inner_norm_nonnegative hB y) _ _ (hu j)).
pose F : set_system P := values @ eventually.
have hF : ProperFilter F by exact: fmap_proper_filter.
have hEvent : F K.
  change (eventually [set j | K (values j)]).
  by exists 0%N=> // j _; exact: hValues.
have hCompact := @bounded_linear_product_compact R V (fun y => C*N y).
have [w [[hLin hBd] hCl]] := hCompact F hF hEvent.
pose f := @HomMap R V R^o (fun y => w y) (introT (asboolP _) hLin).
have hf y : `|f y| <= C*N y.
  rewrite ler_norml; apply/andP; split; last exact: hBd y.
  have h := hBd (-y).
  change (is_true (f (-y) <= C*N (-y))) in h.
  by rewrite (linearN (hom_as_linear f)) inner_normN in h; rewrite lerNl.
have hSym : is_symmetric_bilinear B := conj (inner_bilinear hB) (inner_symmetric hB).
have hBound y : 1*B y y <= B y y <= 1*B y y by rewrite mul1r lexx.
have [z [hz [hNorm _]]] := @giusti_10_15_coercive_weak_solution R V B B hB hH hSym
  1 1 ltr01 hBound (hom_as_linear f) C hC hf.
exists z; split; first by rewrite mul1r in hNorm.
move=> j0 tests epsilon he.
pose U : set P := [set A | forall y, y \in tests -> `|A y-w y| < epsilon].
have hU : nbhs w U := @product_coordinate_nbhs R V w tests epsilon he.
pose V0 : set P := [set A | exists j, (j0 <= j)%N /\ A=values j].
have hV0 : F V0.
  change (eventually [set j | V0 (values j)]).
  by exists j0=> // j hj; exists j.
have [A [[j [hj hA]] hAU]] := hCl V0 U hV0 hU.
exists j; split=> // y hy.
have h := hAU y hy; rewrite hA /values in h.
have hZ : w y = B y z.
  by rewrite (inner_symmetric hB y z) hz.
by rewrite -hZ.
Qed.
End BoundaryHilbertWeakCluster.
