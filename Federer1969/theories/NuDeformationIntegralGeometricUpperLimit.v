(** Federer (1969), 4.2.13--14, pp. 410--411, modulo nu in
    4.2.26, p. 431. Separate eventual upper bounds permit taking
    the limit of ordinary costs and the bounded modular projection. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal.
From Federer Require Import ExtendedRealOrderLimit NonnegativeSum
  NonnegativeSeriesTails.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section NuGeometricUpperLimit.
Variable R : realType.

(** Source for [nu_deformation_geometric_eventual_upper]:
    the one-sided estimate in 4.2.13 of Federer, p. 410, as
    approximants are taken in 4.2.26, p. 431. *)
Definition nu_deformation_geometric_eventual_upper (u : nat -> \bar R) l :=
  forall e : R, (0 < e)%R -> exists N, forall i, (N <= i)%N -> u i <= l + e%:E.
Local Notation upper := nu_deformation_geometric_eventual_upper.

(** Source for [nu_deformation_geometric_upper_limit]:
    2.1.1, p. 51, applied to the finite limiting masses in the
    4.2.13 estimates, p. 410. *)
Lemma nu_deformation_geometric_upper_limit u l :
  l \is a fin_num -> extended_order_limit u l -> upper u l.
Proof.
move=> hl [_ hUp] e he.
have hE : l < l + e%:E.
  rewrite -(fineK hl) -EFinD lte_fin; by rewrite ltrDl.
have [N hN] := hUp _ hE.
by exists N=> i hi; exact: ltW (hN i hi).
Qed.

(** Source for [nu_deformation_geometric_upper_add]: the respective
    projection and ordinary homotopy terms of Federer 4.2.13, p. 410. *)
Lemma nu_deformation_geometric_upper_add f g l r :
  upper f l -> upper g r -> upper (fun i => f i + g i) (l + r).
Proof.
move=> hF hG e he.
have hE : (0 < e / 2)%R by rewrite divr_gt0.
have [N hN] := hF _ hE.
have [M hM] := hG _ hE.
exists (maxn N M)=> i hi.
have hNi := hN i (leq_trans (leq_maxl _ _) hi).
have hMi := hM i (leq_trans (leq_maxr _ _) hi).
apply: le_trans (leeD hNi hMi) _.
by rewrite -addeA [((e / 2)%:E + (r + (e / 2)%:E))]addeCA
  -EFinD -splitr !addeA.
Qed.

(** Source for [nu_deformation_geometric_upper_mono]: the mass
    majorizations in Federer 4.2.13, p. 410. *)
Lemma nu_deformation_geometric_upper_mono f g l :
  (forall i, f i <= g i) -> upper g l -> upper f l.
Proof.
move=> hFG hG e he; have [N hN] := hG e he.
by exists N=> i hi; exact: le_trans (hFG i) (hN i hi).
Qed.

(** Source for [nu_deformation_geometric_upper_bound]: the
    approximating sequence bound in Federer 4.2.26, p. 431,
    with the 4.2.13 projection estimate. *)
Lemma nu_deformation_geometric_upper_bound q f l :
  (forall i, q <= f i) -> upper f l -> q <= l.
Proof.
move=> hQ hF; apply/lee_addgt0Pr=> e he.
have [N hN] := hF e he.
exact: (le_trans (hQ N) (hN N (leqnn _))).
Qed.

(** Source for [nu_deformation_geometric_summable_subsequence_zero]:
    the summable ordinary errors in Federer 4.2.26, pp. 429 and 431,
    vanish along the common increasing subsequence. *)
Lemma nu_deformation_geometric_summable_subsequence_zero
    (f : nat -> \bar R) phi :
  (forall i, (i <= phi i)%N) -> (forall i, 0 <= f i) ->
  nonnegative_sum setT f < +oo ->
  extended_order_limit (fun i => f (phi i)) 0.
Proof.
move=> hIndex h0 hSum.
have [_ hHigh] := nonnegative_series_tail_limit h0 hSum.
split=> b hb.
  exists 0%N=> i _; exact: lt_le_trans hb (h0 (phi i)).
have [N hN] := hHigh b hb.
exists N=> i hi.
apply: le_lt_trans _ (hN (phi i) (leq_trans hi (hIndex i))).
exact: (@nonnegative_sum_term R nat [set k | (phi i <= k)%N] f
  (phi i) (leqnn _)).
Qed.
End NuGeometricUpperLimit.
