(** MK2, Corollary 3.17. The minimum Lipschitz bound on the
    unit parameter interval is the minimum path length, by
    arclength reparametrisation of each competitor. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import CurveVariationUP RealMetricBackground.
From MK2 Require Import ReachCompactPaths ReachShortestPaths ReachPathArclength.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachMinimumLength.
Variables (R : realType) (Y : metricType R).
Local Notation U := R^o.
Local Notation path := (@mk2_compact_path_family R Y).

Theorem mk2_shortest_path_length (K : set Y) (a b : Y) (C : R) :
  compact K -> 0 <= C ->
  (exists f : U -> Y, path K C f /\ f 0=a /\ f 1=b) ->
  exists (d : R) (f : U -> Y), 0 <= d /\ d <= C /\ path K d f /\
    f 0=a /\ f 1=b /\ fine (curve_variation f 0 1)=d /\
    forall L (g : U -> Y), 0 <= L -> path K L g ->
      g 0=a -> g 1=b -> d <= fine (curve_variation g 0 1).
Proof.
move=> hK hC hExists.
have [d [f [hd [hdC [hf [hfa [hfb hMin]]]]]]] :=
  @mk2_shortest_path_lipschitz_constant R Y K a b C hK hC hExists.
have hMinimum L (g : U -> Y) : 0 <= L -> path K L g ->
    g 0=a -> g 1=b -> d <= fine (curve_variation g 0 1).
  move=> hL hg hga hgb.
  have [h0 [hUpper [G [hG0 [hG1 [hGK hGL]]]]]] :=
    @mk2_lipschitz_path_arclength R Y K g L hL hg.1 hg.2.
  apply: (hMin _ G h0); first exact (conj hGK hGL).
  - by rewrite hG0 hga.
  - by rewrite hG1 hgb.
have [h0 [hLen _]] := @mk2_lipschitz_path_arclength R Y K f d hd hf.1 hf.2.
have hEq : fine (curve_variation f 0 1)=d.
  by apply/eqP; rewrite eq_le hLen (hMinimum d f hd hf hfa hfb).
by exists d,f; do 6 (split=> //).
Qed.
End ReachMinimumLength.
