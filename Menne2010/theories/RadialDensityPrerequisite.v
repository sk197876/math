(** Menne (2010), proof of Lemma 3.15(4), p. 394, cites
    Menne (2009), 2.5. Apply the radial density lower bound
    to the local rectifiable representation used in 3.3. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Menne2009 Require Import RadialDensityLowerBound.
From Menne2010 Require Import Menne2009Statements.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.

Theorem menne2009_2_5_radial (R : realType) : menne2009_2_5_statement R.
Proof.
move=> m [|n] gamma epsilon // _ gamma0 iso eps_range.
move=> a r V W mu eta _ [is_V [c [E [c0 E_W meas_E rect_E representation]]]]
  finite_eta density centre small rho rho_range.
rewrite -exprMn.
exact: (@menne2009_2_5_radial_density_growth R (n.+1+m) n a r V gamma epsilon
  c E gamma0 eps_range iso is_V finite_eta c0 E_W meas_E rect_E
  representation density centre small rho rho_range).
Qed.
