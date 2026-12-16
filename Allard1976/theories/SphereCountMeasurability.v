(** Allard and Almgren (1976), proof of 3(2)–(4), p. 90.
    On a compact portion of the support, the radial fibres with
    at least a prescribed number of points form a Borel set of
    radii. Use compact families of separated configurations. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions cardinality reals ereal topology function_spaces normed_module pseudometric_normed_Zmodule num_normedtype.
From Federer Require Import RealMetricBackground MetricPairDistance TopologicalProductMaps
  TopologicalBorel BorelRegularMeasureUP MeasureUP EuclideanLebesgueBoxes LebesgueScalarMeasure
  FiniteMetricSeparation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphereCountMeasurability.
Variables (R : realType) (X : metricType R) (S : set X) (a : X) (k : nat).
Local Notation Y := (real_line_metric R).
Local Notation I := 'I_k.+1.
Local Notation P := (prod_topology (fun _ : I => X)).
Local Notation radius := (fun x : X => (mdist a x : Y)).
Local Notation fibre r := (S `&` [set x : X | radius x = r]).
Local Notation sep n := ((n.+1%:R:R)^-1).

Theorem allard_almgren_3_6_sphere_count_superlevel_borel :
  compact S -> borel_set [set r : Y | exists f : I -> X, injective f /\ forall i, fibre r (f i)].
Proof.
move=> compact_S.
pose C := [set f : P | forall i, S (f i)].
pose H := [set f : P | forall i, radius (f i) = radius (f ord0)].
pose E n := [set f : P | forall i j, i != j -> sep n <= mdist (f i) (f j)].
pose output := (fun f : P => radius (f ord0)).
have cont_coord i : continuous (fun f : P => f i).
  exact: (@proj_continuous I (fun _ => X) i).
have radius_cont : continuous radius.
  have pair : continuous (fun x : X => (a,x)).
    apply: topological_pair_continuous; first exact: cst_continuous.
    by move=> x; exact: cvg_id.
  by move=> x; exact (continuous_comp (pair x) (@metric_pair_distance_continuous R X (a,x))).
have radii_cont i : continuous (fun f : P => radius (f i)).
  by move=> f; exact (continuous_comp (cont_coord i f) (radius_cont (f i))).
have compact_C : compact C := @tychonoff I (fun _ => X) (fun _ => S) (fun _ => compact_S).
have closed_H : closed H.
  have -> : H = \bigcap_(i : I) (fun f : P => (radius (f i) - output f : Y)) @^-1` [set (0:Y)].
    apply/seteqP; split=> f.
    - move=> at_f i _.
      change (radius (f i) - output f = 0).
      apply/eqP; rewrite subr_eq0; apply/eqP.
      exact: at_f.
    move=> at_f i.
    have zero : radius (f i) - output f = 0 := at_f i Logic.I.
    by apply/eqP; rewrite -subr_eq0 zero.
  apply: closed_bigI=> i _; apply: preimage_closed.
  - move=> f _.
    exact: (@continuousB R R^o P (fun u => radius (u i)) output f (radii_cont i f) (radii_cont ord0 f)).
  exact: closed_eq.
have closed_E n : closed (E n).
  have -> : E n = \bigcap_(ij in [set ij : I*I | ij.1 != ij.2])
      (fun f : P => (mdist (f ij.1) (f ij.2) : Y)) @^-1` [set r : Y | sep n <= r].
    apply/seteqP; split=> f.
    - by move=> at_f [i j] different; exact: at_f i j different.
    by move=> at_f i j different; exact: (at_f (i,j) different).
  apply: closed_bigI=> [[i j]] _; apply: preimage_closed; last exact: closed_ge.
  have pairs : continuous (fun f : P => (f i, f j)).
    exact: topological_pair_continuous (cont_coord i) (cont_coord j).
  by move=> f _; exact (continuous_comp (pairs f) (@metric_pair_distance_continuous R X (f i, f j))).
pose K n := (H `&` E n) `&` C.
have compact_K n : compact (K n).
  by rewrite /K setIC; exact: compact_closedI compact_C (closedI closed_H (closed_E n)).
have image_borel n : borel_set (output @` K n).
  apply: closed_borel_set.
  apply: (compact_closed (@metric_hausdorff R Y)).
  apply: (continuous_compact _ (compact_K n)).
  exact: continuous_subspaceT (radii_cont ord0).
have decomposition : [set r : Y | exists f : I -> X, injective f /\ forall i, fibre r (f i)] =
  \bigcup_n (output @` K n).
  apply/seteqP; split=> r.
  - move=> [f [inj f_fibre]].
    pose points := [fset f i | i : I]%fset.
    have belongs i : f i \in points by apply/imfsetP; exists i.
    have [e [e0 separated]] := @finite_metric_points_separated R X points.
    pose n := Num.bound e^-1.
    have large_n : e^-1 < (n%:R:R) by apply: archi_boundP; rewrite invr_ge0 ltW.
    have inv_bound : sep n < e.
      have bound : e^-1 < (n.+1%:R:R) by apply: lt_le_trans large_n _; rewrite ler_nat.
      have inv_e0 : 0 < e^-1 by rewrite invr_gt0.
      by rewrite -[ltRHS](invrK e) (@ltf_pV2 R _ _ (ltr0n R n.+1) inv_e0).
    exists n; first exact: Logic.I.
    exists f; last exact: (f_fibre ord0).2.
    split; last by move=> i; exact: (f_fibre i).1.
    split.
    + by move=> i; rewrite /output (f_fibre i).2 (f_fibre ord0).2.
    move=> i j different.
    have images : f i != f j by apply/eqP=> eq; move: different; rewrite (inj _ _ eq) eqxx.
    exact: (le_trans (ltW inv_bound) (separated _ _ (belongs i) (belongs j) images)).
  move=> [n _ [f [[equal separated] inside] <-]].
  exists f; split.
  - move=> i j same; case: (eqVneq i j)=> // different.
    have h := separated i j different.
    by rewrite same mdistxx leNgt invr_gt0 ltr0n in h.
  by move=> i; split; [exact: inside|exact: equal].
rewrite decomposition.
exact: (borel_set_countable_union (countableP _) (fun n _ => image_borel n)).
Qed.

End SphereCountMeasurability.
