(** Menne (2010), proof of Lemma 3.7, p. 383.
    A sequence whose values approach the supremum has a
    subsequence converging in the compact family. Continuity
    of the mass ratio identifies the value at its limit. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology normedtype sequences lra.
From Allard Require Import AllardExtendedLimits.
From Menne2010 Require Import ConeLowerBoundLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryRatioAttainment.
Variables (R : realType) (X : choiceType) (F : set X) (ratio : X -> R).

Theorem menne_3_7_stationary_ratio_attainment M :
  F !=set0 -> (forall x, F x -> ratio x <= M) ->
  (forall x_ : nat -> X, (forall j, F (x_ j)) ->
    exists (phi : nat -> nat) (x : X), F x /\
      (forall j, (phi j < phi j.+1)%N) /\
      (fun j => (ratio (x_ (phi j)) : R^o)) @ \oo --> ratio x) ->
  exists x, F x /\ ratio x = sup (ratio @` F).
Proof.
move=> nonempty bounded compact_continuous.
pose S := ratio @` F.
pose top := sup S.
have has_top : has_sup S.
  split; first by have [x Fx] := nonempty; exists (ratio x), x.
  by exists M=> b [x Fx <-]; exact: bounded x Fx.
pose error j := ((j.+1%:R:R)^-1).
have error0 j : 0 < error j by rewrite /error invr_gt0 ltr0n.
have choose_x j : exists x, F x /\ top-error j < ratio x.
  have [_ [x Fx <-] close] := sup_adherent (error0 j) has_top.
  by exists x.
have [x_ points] := choice choose_x.
have eventually_small d : 0 < d -> \forall j \near \oo, error j < d.
  move=> d0.
  have inverse0 : 0 < d^-1 by rewrite invr_gt0.
  have archi := @archi_boundP R d^-1 (ltW inverse0).
  exists (Num.bound d^-1)=> // j /= j_large.
  have bound : d^-1 < j.+1%:R.
    apply: lt_le_trans archi _.
    by rewrite ler_nat; exact: leq_trans j_large (leqnSn j).
  have j0 : 0 < (j.+1%:R:R) by rewrite ltr0n.
  by rewrite /error -[d]invrK (@ltf_pV2 R _ _ j0 inverse0).
have approximates : (fun j => (ratio (x_ j) : R^o)) @ \oo --> top.
  apply: real_cvg_eventual_bounds=> c comparison.
  - have diff0 : 0 < top-c by rewrite subr_gt0.
    apply: (filterS _ (eventually_small _ diff0))=> j small.
    have close := (points j).2; lra.
  - apply: filterE=> j.
    have upper : ratio (x_ j) <= top.
      apply: (sup_upper_bound has_top); by exists (x_ j)=> //; exact: (points j).1.
    exact: le_lt_trans upper comparison.
have [phi [x [Fx [increasing converges]]]] := compact_continuous x_ (fun j => (points j).1).
have subsequence := cvg_comp phi (fun j => (ratio (x_ j) : R^o)) (menne_increasing_cvg increasing) approximates.
exists x; split=> //.
exact: (@cvg_unique R^o (@norm_hausdorff R _) _ _ _ _ converges subsequence).
Qed.

End StationaryRatioAttainment.
