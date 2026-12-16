(** MK2, Corollary 3.17. Minimise the Lipschitz constant of
    paths with fixed endpoints on the unit parameter interval.
    The compact path family is obtained by Arzelà–Ascoli. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology normedtype lra.
From mathcomp Require Import topology_theory.function_spaces.
From Federer Require Import MetricPairDistance RealMetricBackground InvariantIntegralExistence
  CompactMaximum TopologicalProductMaps.
From MK2 Require Import ReachCompactPaths.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachShortestPaths.
Variables (R : realType) (Y : metricType R).
Local Notation U := R^o.
Local Notation F := ({ptws U -> Y}).
Local Notation P := (U * F)%type.

Theorem mk2_shortest_path_lipschitz_constant (K : set Y) (a b : Y) (C : R) :
  compact K -> 0 <= C ->
  (exists f : U -> Y, mk2_compact_path_family K C f /\ f 0=a /\ f 1=b) ->
  exists (d : R) (f : U -> Y), 0 <= d /\ d <= C /\
    mk2_compact_path_family K d f /\ f 0=a /\ f 1=b /\
    forall L (g : U -> Y), 0 <= L -> mk2_compact_path_family K L g ->
      g 0=a -> g 1=b -> d <= L.
Proof.
move=> hK hC [f0 [h0 [ha hb]]].
pose B : set F := mk2_compact_path_family K C.
pose J : set U := `[0,C].
pose Eval (t : U) (x : P) := x.2 t.
have hEval t : continuous (Eval t).
  move=> x; exact: continuous_comp (@second_projection_continuous U F x) (@mk2_pointwise_path_evaluation_continuous R Y t x.2).
pose Endpoints : set P := [set x | Eval 0 x=a /\ Eval 1 x=b].
have hEndEq : Endpoints = (Eval 0 @^-1` [set a]) `&` (Eval 1 @^-1` [set b]).
  by [].
have hEnd : closed Endpoints.
  rewrite hEndEq; apply: closedI.
  - apply: preimage_closed; first by move=> x _; apply: hEval.
    exact (compact_closed (@metric_hausdorff R Y) (@compact_set1 (Y:topologicalType) a)).
  - apply: preimage_closed; first by move=> x _; apply: hEval.
    exact (compact_closed (@metric_hausdorff R Y) (@compact_set1 (Y:topologicalType) b)).
pose Bounds : set P := \bigcap_(st in [set: (U*U)%type])
  [set x : P | mdist (Eval st.1 x) (Eval st.2 x) <= x.1 * `|st.1-st.2|].
have hBounds : closed Bounds.
  apply: closed_bigI=> st _.
  case: st=> s t.
  pose A (x : P) : Y*Y := (Eval s x,Eval t x).
  have hA : continuous A := topological_pair_continuous (hEval s) (hEval t).
  have hDist : continuous (fun x : P => (mdist (Eval s x) (Eval t x) : U)).
    move=> x; exact: continuous_comp (hA x) (@metric_pair_distance_continuous R Y (A x)).
  have hRight : continuous (fun x : P => (x.1 * `|s-t| : U)).
    move=> x; exact (@continuousM R [the topologicalType of P] (fun p:P=>p.1)
      (fun _=>`|s-t|) x (@first_projection_continuous U F x)
      (@cst_continuous [the topologicalType of P] U `|s-t| x)).
  pose DF (x:P) : U := x.1 * `|s-t| - mdist (Eval s x) (Eval t x).
  have hDF : continuous DF.
    move=> x; exact (@continuousB R U [the topologicalType of P] _ _ x (hRight x) (hDist x)).
  have hSet : [set x:P | mdist (Eval s x) (Eval t x) <= x.1 * `|s-t|] =
      DF @^-1` [set u:U | 0 <= u].
    by apply/seteqP; split=> x /=; rewrite /DF subr_ge0.
  rewrite /= hSet; apply: preimage_closed; last exact: closed_ge.
  by move=> x _; apply: hDF.
pose Feasible : set P := (J `*` B) `&` Endpoints `&` Bounds.
have hJC : compact J := @segment_compact R 0 C.
have hBC : compact B := @mk2_lipschitz_path_family_compact R Y a K C hK hC.
have hProd : compact (J `*` B) := compact_setX hJC hBC.
have hFeasible : compact Feasible.
  by rewrite /Feasible -setIA; apply: compact_closedI hProd (closedI hEnd hBounds).
have hF0 : Feasible (C,(f0:F)).
  split; first by split; [split=> //; change (0 <= C <= C); rewrite hC lexx | split].
  by move=> [x y] _; exact: h0.2 x y.
have hNonempty : Feasible !=set0 by exists (C,(f0:F)).
have hNeg : continuous (fun p:P => -p.1).
  move=> p; exact: continuousN (@first_projection_continuous U F p).
have [x [hPoint hMin]] := @continuous_compact_maximum R [the topologicalType of P]
  Feasible (fun p:P=> -p.1) hNonempty hFeasible hNeg.
destruct x as [d f].
have [[hPair hEnds] hL] := hPoint.
have [hd hf] : J d /\ B f := hPair.
have /andP [hd0 hdC] : 0<=d<=C := hd.
exists d,f; split=> //; split=> //.
split; first by split; [exact: hf.1|move=> x y; exact: hL (x,y) Logic.I].
split; first exact hEnds.1.
split; first exact hEnds.2.
move=> L g hL0 hg hga hgb.
case: (leP L C)=> hLC; last exact: le_trans hdC (ltW hLC).
have hG : B g.
  split; first exact hg.1.
  move=> x y; exact: le_trans (hg.2 x y) (ler_wpM2r (normr_ge0 (x-y)) hLC).
have hG' : Feasible (L,(g:F)).
  split; first by split; [split=> //; change (0<=L<=C); rewrite hL0 hLC|split].
  by move=> [x y] _; exact: hg.2 x y.
by move: (hMin _ hG'); rewrite /= lerN2.
Qed.
End ReachShortestPaths.
