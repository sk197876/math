(** Federer (1969), 4.2.26, p. 431. Sum the actual cubical
    step limits in one compact to identify the homotopy chain
    in the modular deformation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet CurrentSpaces
  RectifiableCurrentApproximationUP RectifiableCurrentWitnesses
  RectifiableCurrentAlgebra FlatChainsModNuSize
  DeformationTheoremAdmissible DeformationTheoremDecomposition
  NuDeformationLimitFlat NuDeformationLimitAlgebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationLiftChainLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu p : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Variable L : smooth_compact_set hNX Full.
Variable a : X.
Local Notation Rect :=
  (@is_rectifiable_current_supported_in R h2 n p.+1 Full hFull L).
Local Notation Lim :=
  (@nu_deformation_flat_limit R h2 n Full hFull nu L p.+1).
Local Notation step i := (@deformation_step R h2 n p i a p).
Local Notation chain := (@deformation_chain R h2 n p a p).

Variables (Y : nat -> C p) (S : nat -> C p.+1).

(** Source for [lift_chain_sum]: Federer 4.2.26, p. 431,
    combine the flat limits of the individual homotopies. *)
Local Lemma lift_chain_sum (I : seq nat) :
  (forall i, i \in I -> Rect (S i) /\ Lim (S i) (fun k => step i (Y k))) ->
  Rect (\sum_(i <- I) S i) /\
  Lim (\sum_(i <- I) S i) (fun k => \sum_(i <- I) step i (Y k)).
Proof.
elim: I=> [|i I ih] hS.
  split; first by rewrite big_nil; exact: rectifiable_current_zero.
  move=> e he; exists 0%N=> k _.
  by rewrite !big_nil subrr nu_flat_size_zero lte_fin.
have [hR hL] := hS i (mem_head i I).
have [hRI hLI] : Rect (\sum_(j <- I) S j) /\
    Lim (\sum_(j <- I) S j) (fun k => \sum_(j <- I) step j (Y k)).
  apply: ih => j hj; apply: hS.
  by rewrite in_cons hj orbT.
split.
  rewrite big_cons; exact: rectifiable_current_add hR hRI.
have e : (fun k => \sum_(j <- i :: I) step j (Y k)) =
    (fun k => step i (Y k) + \sum_(j <- I) step j (Y k)).
  by apply: funext=> k; rewrite big_cons.
by rewrite e big_cons; exact: nu_deformation_flat_limit_add hL hLI.
Qed.

(** Source for [nu_deformation_lift_chain_flat_limit]:
    the finite sum defining the homotopy part in Federer
    4.2.9, p. 407, preserves the step limits on p. 431. *)
Lemma nu_deformation_lift_chain_flat_limit :
  (forall i, (p <= i)%N -> (i <= n)%N ->
    Rect (S i) /\ Lim (S i) (fun k => step i (Y k))) ->
  Rect (\sum_(p <= i < n.+1) S i) /\
  Lim (\sum_(p <= i < n.+1) S i) (fun k => chain (Y k)).
Proof.
move=> hS; rewrite /deformation_chain.
apply: lift_chain_sum => i; rewrite mem_index_iota=> /andP [hpi hin].
exact: hS i hpi hin.
Qed.
End NuDeformationLiftChainLimit.
