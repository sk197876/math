(** Federer (1969), 5.2.2, p. 533. The Hölder bound on the
    derivatives survives convergence on compact sets. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import HolderConstant RealPower LipschitzCompactConvergence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [holder_pointwise_limit_bound]: Federer 5.2.2, p. 533,
    conclusion (h_\delta(Dg)\le\beta). Pointwise convergence on the
    original domain suffices to pass the two-point inequality to the limit. *)
Theorem holder_pointwise_limit_bound (R : realType) (I : Type)
    (X Y : metricType R) (F : set_system I) (hF : ProperFilter F)
    (U : set X) (f : I -> X -> Y) (g : X -> Y) (delta c : R) :
  (forall i, is_holder_bound U (f i) delta c) ->
  (forall x, U x -> forall e, 0 < e ->
    F [set i | mdist (g x) (f i x) < e]) ->
  is_holder_bound U g delta c.
Proof.
move=> hHolder hLimit.
have [i hi] := filter_ex (filterT : F setT).
split; first exact: (hHolder i).1.
move=> x y hx hy.
pose b := c * real_power (mdist x y) delta.
change (mdist (g x) (g y) <= b).
case: (lerP (mdist (g x) (g y)) b)=> // hb.
pose e := (mdist (g x) (g y) - b) / 3.
have he : 0 < e by rewrite divr_gt0 // subr_gt0.
have hX := hLimit x hx e he.
have hY := hLimit y hy e he.
have [j [hjx hjy]] := filter_ex (filterI hX hY).
have hFirst := metric_triangle (g x) (f j x) (g y).
have hSecond := metric_triangle (f j x) (f j y) (g y).
have hXY := (hHolder j).2 x y hx hy.
change (is_true (mdist (f j x) (f j y) <= b)) in hXY.
change (is_true (mdist (g x) (f j x) < e)) in hjx.
change (is_true (mdist (g y) (f j y) < e)) in hjy.
rewrite (metric_sym (f j y) (g y)) in hSecond.
move: hjx hjy.
rewrite /e.
lra.
Qed.

(** Source for [holder_local_uniform_limit_bound]: Federer 5.2.2,
    p. 533, compact-uniform convergence of the derivative fields.
    Apply the preceding bound to singleton compact sets. *)
Corollary holder_local_uniform_limit_bound (R : realType) (I : Type)
    (X Y : metricType R) (F : set_system I) (hF : ProperFilter F)
    (U : set X) (f : I -> X -> Y) (g : X -> Y) (delta c : R) :
  (forall i, is_holder_bound U (f i) delta c) ->
  (forall K, compact K -> K `<=` U -> forall e, 0 < e ->
    F [set i | forall x, K x -> mdist (g x) (f i x) < e]) ->
  is_holder_bound U g delta c.
Proof.
move=> hHolder hLimit.
apply: (@holder_pointwise_limit_bound R I X Y F hF U f g delta c hHolder).
move=> x hx e he.
have hxU : [set x] `<=` U by move=> y ->.
have hh := hLimit [set x] (@compact_set1 X x) hxU e he.
have hSub :
    [set i | forall y, [set x] y -> mdist (g y) (f i y) < e] `<=`
    [set i | mdist (g x) (f i x) < e].
  move=> i hi; exact: hi x erefl.
exact: (@filterS I F (@filter_filter I F hF) _ _ hSub hh).
Qed.
