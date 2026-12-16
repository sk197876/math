(** MK2, Remark 4.2. Operator norms and the evaluation of
    the differential of a field of endomorphisms. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear TraceCyclic GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP EuclideanHomOperator FiniteCoordinates HomSpaceTopology
  NormDifferentialUP NormFiniteLinearBound NormClassOneUP NormClassOneLaws
  ContinuousOperatorUP ContinuousOperatorNorm NormOperatorNorm NormOperatorNormUP
  NormClassZeroPostcompose NormClassZeroBilinear NormBoundedBilinearUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightNearestSecondOperator.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation J := (Hom X H).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation GN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).

Definition mk2_height_second_operator_norm (F : J) : R :=
  norm_operator_norm GN GO (@norm_finite_linear_bounded R X H N ON GN GO
    n (@coordinate_basis R n) (@coordinate_basisP R n) F).

Local Notation ON2 := mk2_height_second_operator_norm.

Lemma mk2_height_second_operator_normP F : is_norm_operator_norm N ON F (ON2 F).
Proof. exact: norm_operator_norm_specification. Qed.

Lemma mk2_height_second_operator_norm_is_norm : is_real_norm ON2.
Proof.
pose E := hom_of_linear (linear_id J).
have hE : @is_continuous_operator_space R X H N ON J E ON2.
  constructor.
  - by move=> f g.
  - move=> F; exists (ON2 F); split.
    + exact: (norm_operator_nonnegative (mk2_height_second_operator_normP F)).
    + exact: (norm_operator_bound (mk2_height_second_operator_normP F)).
  - by move=> F hF; exists F.
  - exact: mk2_height_second_operator_normP.
exact (@continuous_operator_norm_is_norm R X H J N ON GO E ON2 hE).
Qed.

Definition mk2_height_swap_operator (F : J) (u : X) : H.
Proof.
refine (@HomMap R X X (fun v=>F v u) (introT (asboolP _) _)).
move=> c v w.
change (F (c*:v+w) u = c*:F v u+F w u).
by rewrite (hom_linear F) hom_addE hom_scaleE.
Defined.

Lemma mk2_height_swap_operatorE (F : J) u v :
  mk2_height_swap_operator F u v = F v u.
Proof. by []. Qed.

Definition mk2_height_swap_operator_map (F : J) : J.
Proof.
refine (@HomMap R X H (mk2_height_swap_operator F) (introT (asboolP _) _)).
move=> c u v; apply: hom_ext=> w.
by rewrite hom_addE hom_scaleE !mk2_height_swap_operatorE (hom_linear (F w)).
Defined.

Definition mk2_height_swap_linear : Hom J J.
Proof.
refine (@HomMap R J J mk2_height_swap_operator_map (introT (asboolP _) _)).
move=> c F G; apply: hom_ext=> u; apply: hom_ext=> v.
change ((c*:F+G) v u = c*:F v u+G v u).
by rewrite !hom_addE !hom_scaleE.
Defined.

Lemma mk2_height_swap_linearE (F : J) u v : mk2_height_swap_linear F u v = F v u.
Proof. by []. Qed.

Local Lemma height_apply_bound (F : H) (u : X) : N (F u) <= ON F * N u.
Proof.
exact: (@hom_operator_norm_bound R X X (@euclidean_inner_product R n) (@euclidean_inner_product R n)
  hP hP n (@coordinate_basis R n) (@coordinate_basisP R n) F u).
Qed.

Local Lemma height_apply_least (F : H) c :
  0<=c -> (forall u, N (F u)<=c*N u) -> ON F<=c.
Proof.
exact: (@hom_operator_norm_least R X X (@euclidean_inner_product R n) (@euclidean_inner_product R n)
  hP hP n (@coordinate_basis R n) (@coordinate_basisP R n) F c).
Qed.

Lemma mk2_height_swap_linear_bound : norm_bounded_linear ON2 ON2 mk2_height_swap_linear.
Proof.
exists 1; split; first exact: ler01.
move=> F; rewrite mul1r.
have hF := mk2_height_second_operator_normP F.
have hF0 := norm_operator_nonnegative hF.
apply: (norm_operator_least (mk2_height_second_operator_normP _) hF0)=> u.
apply: height_apply_least; first exact: mulr_ge0 hF0 (inner_norm_nonnegative hP u).
move=> v; rewrite mk2_height_swap_linearE.
apply: le_trans (height_apply_bound (F v) u) _.
rewrite (mulrAC (ON2 F) (N u) (N v)).
exact (ler_wpM2r (inner_norm_nonnegative hP u) (norm_operator_bound hF v)).
Qed.

Lemma mk2_height_compose_operator_bound : norm_bounded_bilinear ON2 ON ON2 (@hom_comp R X X H).
Proof.
split; first exact: (@hom_comp_bilinear R X X H).
exists 1; split; first exact: ler01.
move=> F G; rewrite mul1r.
have hF := mk2_height_second_operator_normP F.
have hG : 0<=ON G by rewrite /ON; exact: hom_operator_norm_nonnegative.
apply: (norm_operator_least (mk2_height_second_operator_normP _)).
- exact: mulr_ge0 (norm_operator_nonnegative hF) hG.
- move=> u; rewrite hom_compE -mulrA.
  exact: le_trans (norm_operator_bound hF (G u))
    (ler_wpM2l (norm_operator_nonnegative hF) (height_apply_bound G u)).
Qed.
End HeightNearestSecondOperator.
