(** OpenAI (2026), Lemma 7.1. Finite rectangular sets of frequencies *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From OpenAI2026aer Require Import FitSumUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitGrid.
Variable m : nat.
Local Notation L := {ffun 'I_m -> int}.
Local Notation P A := {ffun 'I_m -> A}.

(** Source for [aer_fit_grid]: blueprint eq:ce:inverse.
    Use the same finite set of frequencies in every coordinate. *)
Definition aer_fit_grid (A : {fset int}) : {fset L} :=
  [fset [ffun i => val ((f : P A) i)] | f : P A].
Local Notation G := aer_fit_grid.

(** Source for [aer_fit_grid_member]: blueprint eq:ce:inverse.
    Membership amounts to the separate coordinate restrictions. *)
Lemma aer_fit_grid_member A (k : L) :
  k \in G A <-> forall i, k i \in A.
Proof.
split.
- move/imfsetP=> [f _ ->] i.
  by rewrite ffunE; exact: valP.
move=> hit; apply/imfsetP.
pose f : P A := [ffun i => @FSetSub _ A (k i) (hit i)].
exists f; first by rewrite inE.
by apply/ffunP=> i; rewrite !ffunE.
Qed.

(** Source for [aer_fit_grid_cover]: blueprint eq:ce:inverse.
    The rectangles are cofinal among all finite sets. *)
Lemma aer_fit_grid_cover (D : {fset L}) :
  exists A : {fset int}, forall B : {fset int}, A `<=` B -> D `<=` G B.
Proof.
pose A := [fset (k : L) (i : 'I_m) | k in D, i in [fset j | j : 'I_m]].
exists A=> B sub; apply/fsubsetP=> k kd.
apply/aer_fit_grid_member=> i; apply: (fsubsetP sub).
apply/imfset2P; exists k=> //; exists i=> //.
by apply/imfsetP; exists i=> //; rewrite inE.
Qed.

(** Source for [aer_fit_grid_factor]: blueprint eq:ce:inverse.
    Distribute the finite products of sums over the coordinate grids. *)
Theorem aer_fit_grid_factor (K : comNzRingType) (u : 'I_m -> int -> K)
    (A : {fset int}) :
  (\sum_(k <- G A) \prod_(i<m) u i (k i)) =
    \prod_(i<m) \sum_(n <- A) u i n.
Proof.
rewrite /G big_imfset /=; last first.
  move=> f g _ _ eqn; apply/ffunP=> i; apply: val_inj.
  by have h := congr1 (fun k : L => k i) eqn; rewrite !ffunE in h.
have eqn : (\prod_(i<m) \sum_(n <- A) u i n) =
    \prod_(i<m) \sum_(n : A) u i (val n).
  by apply: eq_bigr=> i _; rewrite big_seq_fsetE.
rewrite eqn bigA_distr_bigA enumT.
apply: eq_bigr=> f _; apply: eq_bigr=> i _.
by rewrite ffunE.
Qed.

(** Source for [aer_fit_grid_dominance]: blueprint eq:ce:inverse.
    A nonnegative finite sum only increases on enlargement to a grid. *)
Lemma aer_fit_grid_dominance (R : realType) (f : L -> R)
    (D : {fset L}) (A : {fset int}) :
  (forall k, 0 <= f k) -> D `<=` G A ->
  (\sum_(k <- D) f k) <= \sum_(k <- G A) f k.
Proof.
move=> pos sub; rewrite (aer_fit_sum_partition _ sub) lerDl.
by apply: sumr_ge0=> i _; exact: pos.
Qed.
End FitGrid.
