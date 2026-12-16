(** Menne (2010), Lemma 3.4, p. 380. Use the density
    lower bound of Menne (2009), 2.6, cited there as
    [11, 2.6], with the isoperimetric constant of 3.3. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Menne2009 Require Import DensityCompactLowerBound.
From Menne2010 Require Import DensityLowerBoundStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.

Theorem menne_3_4 (R : realType) : menne_3_4_statement R.
Proof.
move=> m [|n] gamma delta // _ gamma0 isoper delta0.
have [epsilon [eps0 bound]] := @menne2009_2_6_density_lower_bound R (n.+1+m) n
  gamma delta gamma0 delta0 isoper.
exists epsilon; split=> //.
move=> a r V W mu eta r0 [is_V [c [E [c0 E_W meas_E rect_E representation]]]]
  finite_eta density centre radial small.
exact: (@bound a r V c E r0 is_V finite_eta c0 E_W meas_E rect_E representation
  density centre radial small).
Qed.
