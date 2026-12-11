(** Federer (1969), 5.2.13, p. 551, and 5.2.14, p. 552, without
    additional hypotheses: the weak equation of 5.2.11, p. 549
    ([federer_5_2_11_weak_equation_holds]) discharges the hypothesis of
    [federer_5_2_13_of_weak_equation], which gives the number gamma of
    5.2.13 for every m >= 1; [federer_5_2_14_of_5_2_13] then gives the
    numbers epsilon and Gamma of 5.2.14. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology.
From Federer Require Import Hom InnerProductUP InnerNorm InnerMetric
  FrozenSystemStatements Federer5213 Federer5213General
  EllipticWeakEquation Federer5214.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section Federer5214Unconditional.
Variables (R : realType) (m k : nat).

(** Source for [federer_5_2_13_unconditional]: Federer 5.2.13, p. 551:
    if 0 < c and 0 < delta < 1, then there exists gamma with the
    property of 5.2.13 for m, n = m + k, c, M and delta. *)
Theorem federer_5_2_13_unconditional (c M delta : R) :
  (0 < m)%N -> 0 < c -> 0 < delta < 1 ->
  exists gamma : R, @federer_5_2_13_property R m k c M delta gamma.
Proof.
move=> hm hc hDelta.
exact: (@federer_5_2_13_of_weak_equation R m k c M delta hm hc hDelta
  (@federer_5_2_11_weak_equation_holds R m k c hm)).
Qed.

(** Source for [federer_5_2_14]: Federer 5.2.14, p. 552: if
    0 < c <= M < oo and 0 < delta < 1, then there exist epsilon > 0
    and Gamma < oo with the property of 5.2.14. *)
Theorem federer_5_2_14 (c M delta : R) :
  (0 < m)%N -> 0 < c -> c <= M -> 0 < delta -> delta < 1 ->
  exists eps Gamma : R,
    0 < eps /\ @federer_5_2_14_conclusion R m k c M delta eps Gamma.
Proof.
move=> hm hc hcM hd0 hd1.
have hDelta : 0 < delta < 1 by rewrite hd0 hd1.
have [gamma hg] := @federer_5_2_13_unconditional c M delta hm hc hDelta.
exact: (federer_5_2_14_of_5_2_13 hc hcM hd0 hd1 hg).
Qed.

End Federer5214Unconditional.
