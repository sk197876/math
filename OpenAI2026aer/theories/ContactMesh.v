(** OpenAI (2026), Section 4.1 and Proposition 4.3.
    A continuation set for a finite collection of tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground TopologicalProductMaps InnerNorm InnerMetric
  InnerNormedTopology GrassmannAbbreviations EuclideanInnerProduct.
From OpenAI2026aer Require Import ContactCell ContactDomain.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Mesh.
Variable R : realType.
Variable X : metricType R.
Variable I : finType.
Local Notation line := (real_line_metric R).
Local Notation Y := (metric_product X [the metricType R of line]).
Variable a : R.
Variable t : I -> R.
Variable q : I -> X -> line.
Variable b : I -> R.

(** Source for [aer_contact_mesh]: blueprint eq:ct:mesh-domain.
    Only the tests at strictly larger scales apply. *)
Definition aer_contact_mesh : set Y :=
  [set y | a <= y.2 /\ forall i, y.2 < t i -> q i y.1 <= b i].
Local Notation D := aer_contact_mesh.
Local Notation K := (@aer_contact_boundary R X D).

(** Source for [aer_contact_mesh_member]: blueprint item:ct:mesh:set. *)
Lemma aer_contact_mesh_member x s :
    D (x,s) <-> a <= s /\ forall i, s < t i -> q i x <= b i.
Proof. by []. Qed.

Hypothesis cq : forall i, continuous (q i).
Let time := @second_projection_continuous X line.
Let space := @first_projection_continuous X line.

Local Lemma test i : continuous (fun y : Y => q i y.1).
Proof.
move=> y; exact (@continuous_comp Y X line _ _ y (@space y) (@cq i y.1)).
Qed.

(** Source for [aer_contact_mesh_closed]: blueprint item:ct:mesh:set.
    Each condition is a union of two closed sets. *)
Lemma aer_contact_mesh_closed : closed D.
Proof.
have eq : D = [set y : Y | a <= y.2] `&`
    \bigcap_(i in setT) ([set y : Y | t i <= y.2] `|`
      [set y : Y | q i y.1 <= b i]).
  apply/seteqP; split=> [[x s] [h tests]|[x s] [h tests]]; split=> //.
  - move=> i _; case: (leP (t i) s)=> e; [by left|by right; exact: tests].
  - move=> i lo; have [hi|ok] := tests i Logic.I; last exact ok.
    by move: hi; rewrite /= leNgt lo.
rewrite eq; apply: closedI.
- exact ((@continuous_closedP Y line _).1 time _ (@closed_ge R a)).
apply: closed_bigI=> i _; apply: closedU.
- exact ((@continuous_closedP Y line _).1 time _ (@closed_ge R (t i))).
exact ((@continuous_closedP Y line _).1 (@test i) _ (@closed_le R (b i))).
Qed.

(** Source for [aer_contact_mesh_domain]: blueprint item:ct:mesh:set.
    Every point at or above the top scale satisfies all
    the conditions. *)
Theorem aer_contact_mesh_domain c :
    0 < a -> a < c -> (forall i, t i <= c) ->
    @aer_contact_domain R X a c D.
Proof.
move=> ap ac top; constructor=> //; first exact aer_contact_mesh_closed.
- by move=> x s [h _].
- move=> x s u [h tests] su.
  split; first exact (le_trans h su).
  move=> i ut; exact (tests i (le_lt_trans su ut)).
- move=> x s cs; split; first exact (le_trans (ltW ac) cs).
  move=> i st; by have := le_trans (top i) cs; rewrite leNgt st.
Qed.

Local Lemma time_above x s v :
    v < s -> nbhs ((x,s) : Y) [set y | v < y.2].
Proof.
move=> vs; apply: (@time (x,s) [set r | v < r]).
by apply: open_nbhs_nbhs; split; first exact: open_gt.
Qed.

(** Source for [aer_contact_mesh_interior]: blueprint item:ct:mesh:boundary.
    Strict inequalities at the current and larger scales
    give a common neighbourhood by finiteness of the mesh. *)
Lemma aer_contact_mesh_interior x s :
    a < s -> (forall i, s <= t i -> q i x < b i) -> interior D (x,s).
Proof.
move=> low strict.
have near_test i : nbhs ((x,s) : Y)
    [set y | y.2 < t i -> q i y.1 <= b i].
  case: (leP s (t i))=> si; last first.
    apply: filterS (@time_above x s _ si)=> y gt lt.
    by move: lt; rewrite ltNge (ltW gt).
  have nb : nbhs (q i x) [set r : line | r < b i].
    apply: open_nbhs_nbhs; split; first exact: open_lt.
    exact (strict i si).
  have close : nbhs ((x,s) : Y) [set y | q i y.1 < b i] :=
    @test i (x,s) [set r : line | r < b i] nb.
  apply: filterS close=> y hy _; exact (ltW hy).
have tests := @filter_forall Y I (fun i y => y.2 < t i -> q i y.1 <= b i)
  (nbhs (x,s)) (nbhs_filter _) near_test.
apply: filterS (filterI (@time_above x s _ low) tests)=> y [hy ht].
by split; first exact (ltW hy).
Qed.

(** Source for [aer_contact_mesh_obstruction]: blueprint
    item:ct:mesh:boundary. At the current scale the test
    may exceed its threshold. At a larger scale it must
    equal the threshold. *)
Theorem aer_contact_mesh_obstruction x s :
    K (x,s) -> a < s ->
    exists i, (t i = s /\ b i <= q i x) \/
      (s < t i /\ q i x = b i).
Proof.
move=> [[_ tests] outside] low.
apply: contrapT=> none; apply: outside.
apply: (@aer_contact_mesh_interior x s low)=> i si.
rewrite ltNge; apply/negP=> hi; apply: none; exists i.
case: (eqVneq (t i) s)=> e; first by left.
have st : s < t i by rewrite lt_neqAle eq_sym e.
right; split=> //; apply/eqP; by rewrite eq_le (tests i st) hi.
Qed.

(** Source for [aer_contact_mesh_hit]: blueprint item:ct:mesh:hit.
    A strict excess at an omitted test prevents a reduction
    of the current scale. *)
Theorem aer_contact_mesh_hit i x :
    D (x,t i) -> b i < q i x -> K (x,t i).
Proof.
move=> dx gt; split=> // inside.
have [r [rt [_ tests]]] := @aer_contact_backward R X D x (t i) inside.
by have := tests i rt; rewrite leNgt gt.
Qed.
End Mesh.

Section Periods.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation V := [the metricType R of X].
Variable I : finType.
Variables l a : R.
Variable t : I -> R.
Variable q : I -> X -> line.
Variable b : I -> R.

(** Source for [aer_contact_mesh_periodic]: blueprint item:ct:mesh:set.
    The lift of a mesh of periodic tests is periodic. *)
Lemma aer_contact_mesh_periodic :
    (forall i x z, q i (x + @aer_contact_lattice_vector R n l z) = q i x) ->
    @aer_contact_periodic_domain R n l (@aer_contact_mesh R V I a t q b).
Proof.
move=> per x s z [lo tests]; split=> // i si.
by rewrite /= per; exact: tests.
Qed.
End Periods.
