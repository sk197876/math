(** Federer (1969), 4.1.28, p. 386: the density field in the final
    line of the proof is the product of the metric density and the
    current's orienting field. Both factors retain their original domains. *)
From mathcomp Require Import all_boot all_order all_algebra reals
  classical_sets functions constructive_ereal topology.
From Federer Require Import PartialFunctionUP MetricDensities.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [metric_density_orientation_field]: the partial vector
    field of Federer 4.1.28, p. 386, last line. It has a value precisely
    where the metric density has a finite real value and the orientation
    is defined in the given open set. *)
Definition metric_density_orientation_field (R : realType) (X : metricType R)
    (V : lmodType R) (m : nat) (U : set X) (mu : set X -> \bar R)
    (O : partial_function (set_type U) V) : partial_function X V.
Proof.
refine (@Build_partial_function X V (fun x z =>
  exists u : set_type U, exists a : R, exists v : V,
    set_val u = x /\ partial_function_graph (metric_density m mu) x a%:E /\
    partial_function_graph O u v /\ a *: v = z) _).
move=> x y z [u [a [v [hu [ha [hv <-]]]]]] [u' [a' [v' [hu' [ha' [hv' <-]]]]]].
have eu : u' = u := val_inj (eq_trans hu' (esym hu)).
subst u'.
have ev : v' = v := partial_function_single_valued hv' hv.
have ea : a' = a := EFin_inj (partial_function_single_valued ha' ha).
by rewrite ev ea.
Defined.

(** Source for [metric_density_orientation_field_graph]: the exact
    value equation for the field of 4.1.28, p. 386. *)
Lemma metric_density_orientation_field_graph (R : realType) (X : metricType R)
    (V : lmodType R) (m : nat) (U : set X) (mu : set X -> \bar R)
    (O : partial_function (set_type U) V) x z :
  partial_function_graph (@metric_density_orientation_field R X V m U mu O) x z <->
  exists u : set_type U, exists a : R, exists v : V,
    set_val u = x /\ partial_function_graph (metric_density m mu) x a%:E /\
    partial_function_graph O u v /\ a *: v = z.
Proof. by []. Qed.
