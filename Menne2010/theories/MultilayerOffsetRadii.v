(** Menne (2010), proof of Lemma 3.11, p. 385. Take a
    subsequence of the normalised target radii in their fixed
    compact interval. The corresponding offsets converge since
    each of their sums with the target radius is one. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals topology normedtype sequences.
From Federer Require Import RealMetricBackground FlatCompactnessFilters.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerOffsetRadii.
Variable R : realType.

Lemma menne_3_11_offset_radii_subsequence (a : R) (d_ t_ : nat -> R) :
  0 < a -> (forall j, a <= t_ j <= 1) -> (forall j, d_ j+t_ j = 1) ->
  exists (psi : nat -> nat) (d t : R),
    [ /\ (forall j, (psi j < psi j.+1)%N), 0 < t, d+t = 1,
      (fun j => (d_ (psi j) : R^o)) @ \oo --> (d:R^o) &
      (fun j => (t_ (psi j) : R^o)) @ \oo --> (t:R^o) ].
Proof.
move=> a0 bounds sum.
pose I : set (real_line_metric R) := [set x | a <= (x : R) <= 1].
have on_I j : I (t_ j) := bounds j.
have compact_I : compact I.
  have same : I = (`[a,1]%classic : set (real_line_metric R)).
    apply/seteqP; split=> x.
    - change (a <= x <= 1 -> x \in `[a,1]).
      by rewrite interval.in_itv.
    - change (x \in `[a,1] -> a <= x <= 1).
      by rewrite interval.in_itv.
  by rewrite same; exact: segment_compact.
have [psi [t [increasing t_I converges]]] := @metric_compact_sequence_member R (real_line_metric R) I
  (fun j => t_ j) compact_I on_I.
have [t_a _] := andP (t_I : a <= t <= 1).
pose d := (1-t : R).
have d_t : d+t = 1 by rewrite /d subrK.
have d_E j : d_ (psi j) = 1-t_ (psi j).
  by rewrite -(sum (psi j)) addrK.
have t_convergence : (fun j => (t_ (psi j) : R^o)) @ \oo --> (t:R^o) := converges.
have d_convergence : (fun j => (d_ (psi j) : R^o)) @ \oo --> (d:R^o).
  under eq_fun do rewrite d_E.
  exact: cvgB (cvg_cst (1:R^o)) t_convergence.
exists psi, d, t; split=> //.
exact: lt_le_trans a0 t_a.
Qed.

End MultilayerOffsetRadii.
