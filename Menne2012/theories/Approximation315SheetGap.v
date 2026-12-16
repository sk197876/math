(** Menne (2010), proof of Lemma 3.15(7)(c)(d), p. 399.
    Transfer Allard 8.9(5) to the affine sheet in orthogonal
    cylinder coordinates. The zero extension has the same operator
    norm as the coordinate sheet derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HomSpaceTopology EuclideanHomOperator FiniteCoordinates TensorUP RealNormUP.
From Allard Require Import AllardGrassmann AllardGraphProjectionBounds.
From Menne2010 Require Import ApproximationStatement.
From Menne2012 Require Import Approximation315CoordinateSections Approximation315Height
  ProjectionPairGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SheetGap.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation IF := (@euclidean_inner_productP R n).
Local Notation IG := (@euclidean_inner_productP R m).
Local Notation E := (R_n R (n+m)).
Local Notation F := (R_n R n).
Local Notation G := (R_n R m).
Local Notation J := (Hom E E).
Local Notation GP := (projection_grassmann R (n+m) n).
Local Notation P S := (set_val S : J).
Local Notation op := (@euclidean_operator_norm R (n+m) (n+m)).
Local Notation slope := (@euclidean_operator_norm R n m).
Variables (T S : GP) (p : Hom E F) (q : Hom E G) (D : Hom F G).

Theorem menne_3_15_sheet_projection_gap :
  menne_3_14_projections T p q ->
  (forall x, P S x = x <-> q x = D (p x)) ->
  op (P T-P S) <= slope D /\
  (slope D)^+2 <= (1+(slope D)^+2)*(op (P T-P S))^+2.
Proof.
move=> projections graph.
have [j [k [pj [pk [qj [qk [norm_j [norm_k inverse]]]]]]]] :=
  menne_3_14_coordinate_sections projections.
pose e := hom_comp k (hom_comp D p).
have eE x : e x = k (D (p x)) by rewrite /e !hom_compE.
have T_formula x : P T x = j (p x).
  have [hp hq] := menne_projection_T_parts projections x.
  by rewrite -(inverse (P T x)) hp hq linear0 addr0.
have e_split x : e (P T x) = e x by rewrite !eE T_formula pj.
have e_image x : P T (e x) = 0 by rewrite eE T_formula pk linear0.
have graph0 x : P T x = x <-> exists y, P T y = y /\ x = y+(0 : J) y.
  split; first by move=> hx; exists x; rewrite hom_zeroE addr0.
  by move=> [y [hy ->]]; rewrite hom_zeroE addr0.
have graph_e x : P S x = x <-> exists y, P T y = y /\ x = y+e y.
  split.
  - move/graph=> hx; exists (j (p x)); split; first by rewrite T_formula pj.
    by rewrite eE pj -hx inverse.
  - move=> [y [hy ->]]; apply/graph.
    have qy : q y = 0 by rewrite -{1}hy T_formula qj.
    by rewrite eE [q (y+_)]linearD [p (y+_)]linearD /= qy qk pk add0r addr0.
have norm_e : op e = slope D.
  apply/eqP; rewrite eq_le; apply/andP; split.
  - apply: hom_operator_norm_least; first exact: hom_operator_norm_nonnegative.
    move=> x; rewrite eE norm_k.
    apply: le_trans (hom_operator_norm_bound IF IG (@coordinate_basisP R n) D (p x)) _.
    exact: (ler_wpM2l (hom_operator_norm_nonnegative IF IG (@coordinate_basisP R n) D)
      (menne_projection_contract projections x).1).
  - apply: hom_operator_norm_least; first exact: hom_operator_norm_nonnegative.
    move=> y; have h := hom_operator_norm_bound IP IP (@coordinate_basisP R (n+m)) e (j y).
    by move: h; rewrite eE pj norm_k norm_j.
have [a b] := @allard_8_9_5 R (n+m) n T T S 0 e
  (fun x => ltac:(by rewrite !hom_zeroE)) e_split
  (fun x => ltac:(by rewrite hom_zeroE linear0)) e_image graph0 graph_e.
have norm_minus : op (0-e) = op e.
  by rewrite sub0r (real_seminorm_negate (@euclidean_operator_norm_is_norm R (n+m) (n+m)).1).
have gap0 : op (P T-P T) = 0.
  by rewrite subrr (real_seminorm_zero (@euclidean_operator_norm_is_norm R (n+m) (n+m)).1).
by rewrite norm_minus norm_e in a b; rewrite gap0 expr2 mul0r subr0 mul1r in b.
Qed.

End SheetGap.
