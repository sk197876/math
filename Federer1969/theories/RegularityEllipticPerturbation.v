(** Federer (1969), 5.2.3, p. 534, as used in 5.2.15, p. 556: a form
    within distance d < c of a form with ellipticity bound c has
    ellipticity bound c - d. The proof uses the Legendre-Hadamard
    characterisation of the ellipticity bound on rank-one maps. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra.
From Federer Require Import Hom InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanRankOneInner
  SymmetricForms
  SymmetricOperatorNorm EllipticSystemForms EllipticRankOneBounds
  EllipticLegendreSufficiency.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityEllipticPerturbation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NR := (fun z : R^o => `|z|).
Local Notation r1 := (@euclidean_rank_one_hom R m k).

(** Source for [regularity_ellipticity_perturbation]: Federer 5.2.3,
    p. 534, the ellipticity bound is stable under perturbations of
    norm less than the bound. *)
Lemma regularity_ellipticity_perturbation (A0 A1 : S_m H R^o 2) (c d : R) :
  is_strong_ellipticity_bound A0 c -> d < c ->
  (symmetric_operator_norm GH.1 NR (A0 - A1)%R <= d%:E)%E ->
  is_strong_ellipticity_bound A1 (c - d).
Proof.
move=> hA0 hdc hd.
have [hc hLH] := (elliptic_legendre_hadamard_equivalence A0 c).1 hA0.
apply/elliptic_legendre_hadamard_equivalence; split.
  by rewrite subr_gt0.
move=> v y.
have hb := elliptic_form_value_bound hd (r1 v y) (r1 v y).
have hn := elliptic_rank_one_norm_squared v y.
have hE : elliptic_form_value (A0 - A1)%R (r1 v y) (r1 v y) =
    elliptic_form_value A0 (r1 v y) (r1 v y) -
    elliptic_form_value A1 (r1 v y) (r1 v y) by [].
rewrite hE -mulrA -expr2 hn in hb.
have h1 := hLH v y.
have h2 := ler_normlW hb.
have hN : 0 <= NX v ^+ 2 * NY y ^+ 2 by rewrite mulr_ge0 // sqr_ge0.
rewrite -mulrA in h1; rewrite -mulrA mulrBl; lra.
Qed.
End RegularityEllipticPerturbation.
