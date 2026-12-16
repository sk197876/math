(** MK2, Lemma 6.11, p. 18. The density associated with a
    fixed coefficient and its coordinate partials is a linear
    function of the Sobolev unknown. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  FiniteCoordinates EuclideanHomInnerCharts SymmetricForms EllipticSymbolOperator.
From MK2 Require Import WeakEllipticFlux WeakFluxDivergence.
From MK2 Require Import DirichletSobolevJets DirichletDensityPath.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletDensityOperator.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation T := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation A := (S_m H R^o 2).
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation F := (GRing.Lmodule.clone R (T -> Y) _).
Local Notation G := (@mk2_6_11_sobolev_gradient R m k).
Local Notation W := (@mk2_6_11_sobolev_hessian R m k).
Variables (a : X -> A) (DA : 'I_m -> 'I_k -> 'I_m -> 'I_k -> X -> Hom X R^o).
Local Notation Q v := (@mk2_6_11_weak_flux_partial R m k a (G v) (W v) DA).
Definition mk2_6_11_sobolev_density (v : V) : F := @mk2_6_11_weak_flux_density R m k (Q v).

Lemma mk2_6_11_sobolev_density_linear : linear mk2_6_11_sobolev_density.
Proof.
move=> c v w.
apply: funext=> x.
rewrite /mk2_6_11_sobolev_density.
have eG : G (c*:v+w) = (fun y => c*:G v y+G w y).
  by apply: funext=> y; exact: mk2_6_11_sobolev_gradient_affine.
have eW : W (c*:v+w) = (fun i l j y => c*W v i l j y+W w i l j y) by [].
rewrite eG eW.
exact: (@mk2_6_11_signed_density_linear_jets R m k a DA (G v) (G w) (W v) (W w) c x).
Qed.

Definition mk2_6_11_sobolev_density_hom : Hom V F :=
  @HomMap R V F mk2_6_11_sobolev_density (introT (asboolP _) mk2_6_11_sobolev_density_linear).

Lemma mk2_6_11_sobolev_density_local v w x :
  (forall j, v j x=w j x) -> mk2_6_11_sobolev_density_hom v x=mk2_6_11_sobolev_density_hom w x.
Proof.
move=> hv; apply/ffunP=> j.
change ((@mk2_6_11_weak_flux_density R m k (Q v) x) j=
    (@mk2_6_11_weak_flux_density R m k (Q w) x) j).
rewrite /mk2_6_11_weak_flux_density !ffunE.
apply: eq_bigr=> i _.
rewrite /mk2_6_11_weak_flux_partial.
apply: eq_bigr=> l _; apply: eq_bigr=> b _.
pose c0 := @elliptic_coefficient R m k (a x) i j l b.
pose c1 := DA i j l b x (@coordinate_basis R m i).
change (c0*W v i l b x+c1*G v x (@coordinate_basis R m l) b =
  c0*W w i l b x+c1*G w x (@coordinate_basis R m l) b).
rewrite !mk2_6_11_sobolev_gradient_entry /mk2_6_11_sobolev_hessian.
by rewrite !hv.
Qed.
End DirichletDensityOperator.
