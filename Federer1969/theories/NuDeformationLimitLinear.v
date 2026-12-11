(** Federer (1969), 4.2.26, p. 431. Admissible deformation
    operators are extended through modulo-nu approximations.
    Their ordinary mass limits preserve linear combinations. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentMassSealed CurrentVariationSubadditive
  CurrentFiniteMassHomogeneity AdmissibleDeformationLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationLimitLinear.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation massBase := (@CurrentMass.value R h2 n m U hU).
Local Notation converges := (@is_admissible_limit R h2 n m U hU).

(** Source for [nu_admissible_limit_linear]: the supporting
    linearity of the mass limits of 4.2.2, p. 397, for extending
    the deformation theorem modulo nu in Federer 4.2.26, p. 431. *)
Lemma nu_admissible_limit_linear (F G : R -> C) (S T : C) (c : R) :
  converges F S -> converges G T ->
  converges (fun r => c *: F r + G r) (c *: S + T).
Proof.
move=> hFS hGT e he.
have hc1 : 0 < `|c| + 1 by rewrite ltr_wpDl ?normr_ge0.
pose a := e / (`|c| + 1).
have ha : 0 < a by rewrite /a divr_gt0.
have [rF [hrF hF]] := hFS a ha.
have [rG [hrG hG]] := hGT a ha.
exists (Num.min rF rG); split; first by rewrite lt_min hrF hrG.
move=> r hr; rewrite lt_min => /andP [hr1 hr2].
have hD1 := hF r hr hr1.
have hD2 := hG r hr hr2.
have hFinite := le_lt_trans hD1 (ltry _).
have eD : c *: S + T - (c *: F r + G r) =
    c *: (S - F r) + (T - G r).
  by rewrite scalerBr opprD addrACA.
rewrite eD.
apply: le_trans (current_mass_subadditive _ _) _.
rewrite (@current_finite_mass_homogeneous R h2 n m U hU (S - F r) c
  hFinite).
have hAbs : (0 <= (`|c|)%:E)%E by rewrite lee_fin normr_ge0.
apply: le_trans (leeD (lee_wpmul2l hAbs hD1) hD2) _.
have eA : `|c| * a + a = e.
  transitivity ((`|c| + 1) * a); first by rewrite mulrDl mul1r.
  by rewrite /a mulrC divfK ?gt_eqF.
by rewrite -EFinM -EFinD eA.
Qed.
End NuDeformationLimitLinear.
