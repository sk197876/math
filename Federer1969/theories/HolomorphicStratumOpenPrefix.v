(** Federer (1969), 4.2.29, p. 435. The corrected frontier
    inclusions of 3.4.12 show that the earlier strata form
    a relatively closed set. The current stratum has an
    open neighbourhood avoiding every earlier stratum. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets cardinality topology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section HolomorphicStratumOpenPrefix.
Variable X : topologicalType.
Variable N : nat.
Variable V : set X.
Hypothesis hV : open V.
Variable S : 'I_N -> set X.
Local Notation prior r := (\bigcup_(j in [set j : 'I_N | (j<r)%N]) S j).
Hypotheses (hSV : forall i, S i `<=` V)
  (hApart : forall i j x, S i x -> S j x -> i = j)
  (hFront : forall i, V `&` closure (S i) `<=` S i `|` prior i).

(** Source for [holomorphic_stratum_prefix_relative_closure]:
    the earlier-stratum frontier condition in 3.4.12 keeps
    each union occurring in the descent of Federer 4.2.29,
    p. 435 closed relative to the common ball. *)
Lemma holomorphic_stratum_prefix_relative_closure r :
  V `&` closure (prior r) `<=` prior r.
Proof.
pose F := \bigcup_(j in [set j : 'I_N | (j<r)%N]) closure (S j).
have hF : closed F.
  apply: (@closed_bigcup X [the choiceType of 'I_N] [set j : 'I_N | (j<r)%N]
    (fun j => closure (S j)) (@finite_finset [the finType of 'I_N] _)).
  by move=> i _; exact: closed_closure.
have hSub : prior r `<=` F.
  by move=> x [i hi hx]; exists i=> //; exact: subset_closure hx.
have hClosure : closure (prior r) `<=` F.
  have h := closureS hSub.
  by rewrite -((@closure_id X F).1 hF) in h.
move=> x [hxV hxPr].
have [i hi hxSi] := @hClosure x hxPr.
have [hxSi' | [j hj hxSj]] := @hFront i x (conj hxV hxSi).
- by exists i.
exists j; last exact hxSj.
exact: ltn_trans hj hi.
Qed.

(** Source for [holomorphic_stratum_open_prefix]: the
    neighbourhood for the 4.2.27 comparison in Federer
    4.2.29, p. 435 contains the entire selected stratum. *)
Lemma holomorphic_stratum_open_prefix (i : 'I_N) :
  exists O, open O /\ O `<=` V /\ S i `<=` O /\
  (O `&` prior i.+1) `<=` S i.
Proof.
pose O := V `\` closure (prior i).
have hClosed : closed (closure (prior i)) := @closed_closure X (prior i).
exists O; split; first exact: openI hV (closed_openC hClosed).
split; first by move=> x [].
split.
- move=> x hx; split; first exact: (@hSV i x hx).
  move=> hxCl.
  have [j hj hxJ] := @holomorphic_stratum_prefix_relative_closure i x
    (conj (@hSV i x hx) hxCl).
  have e := @hApart j i x hxJ hx.
  change (is_true ((j < i)%N)) in hj.
  by rewrite e ltnn in hj.
move=> x [[hxV hxCl] [j hj hxJ]].
have hj' : (j <= i)%N := hj.
move: hj'; rewrite leq_eqVlt=> /orP [/eqP e | hjlt].
- have e' : j = i := val_inj e; by rewrite -e'.
exfalso; apply: hxCl; apply: subset_closure.
by exists j.
Qed.
End HolomorphicStratumOpenPrefix.
