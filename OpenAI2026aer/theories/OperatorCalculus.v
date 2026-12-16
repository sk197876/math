(** OpenAI (2026), §2, blueprint lt:new-projection-field and
    lt:new-codazzi. Derivatives with values in a space of linear maps. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneNormalization NormOperatorNormUP ContinuousOperatorUP
  NormRegularity NormRegularityDerivativeField NormRegularityLinearMaps NormRegularityBilinear
  NormBoundedBilinearUP ContinuousMultilinearUP ContinuousMultilinearSealed
  ContinuousMultilinearOne ContinuousMultilinearNorm
  NormSecondDifferenceUP NormSecondDifferenceEstimate NormSecondDifferenceSymmetry
  NormDifferentialBilinearProduct NormDifferentialLinear NormRegularityOperations.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OperatorCalculus.
Variable R : realType.
Variables X Y : lmodType R.
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY).
Local Notation H := (Hom X Y).
Variable ON : H -> R.
Hypotheses (hON : is_real_norm ON) (op : forall L, is_norm_operator_norm NX NY L (ON L)).
(** Source for [aer_evaluation_bound]: blueprint lt:new-projection-field,
    item:lt:pf:class. Evaluation is bilinear with bound one. *)
Lemma aer_evaluation_bound :
  norm_bounded_bilinear ON NX NY (fun L : H => fun x => L x).
Proof.
split.
- split; first by move=> x; exact: hom_eval_linear.
  by move=> L; exact: hom_linear.
exists 1; split; first exact: ler01.
by move=> L x; rewrite mul1r; exact: (norm_operator_bound (op L)).
Qed.

(** Source for [aer_derivative_field]: Federer (1969), 3.1.11,
    pp. 219–220, as in Allard's finite Euclidean differential
    lemma. The target may itself be a space of linear maps. *)
Lemma aer_derivative_field (A : set X) (f : X -> Y) k :
  norm_class hNX hNY A f k.+1 ->
  exists D : X -> H, norm_class hNX hON A D k /\
    forall a, A a -> has_norm_differential NX NY A f a (D a).
Proof.
move=> hf.
pose Z := @ContinuousMultilinear.space R 1%N X Y NX NY hNX hNY.
pose ev := @ContinuousMultilinear.evaluation R 1%N X Y NX NY hNX hNY.
pose ZN := @ContinuousMultilinear.norm R 1%N X Y NX NY hNX hNY.
pose hZ := @ContinuousMultilinear.laws R 1%N X Y NX NY hNX hNY.
pose hZN := continuous_multilinear_norm_is_norm hNY hZ.
pose F := @continuous_multilinear_one_evaluation R X Y Z NX NY ev ZN hZ.
have [G [hg dg]] := @norm_class_derivative_field R X Y NX NY hNX hNY A f k hf.
have bound : norm_bounded_linear ZN ON F.
  exists 1; split; first exact: ler01.
  move=> z; rewrite mul1r; apply: (norm_operator_least (op _)).
  - exact: (norm_operator_nonnegative (continuous_multilinear_one_norm_laws hZ z)).
  move=> v; exact: (norm_operator_bound (continuous_multilinear_one_norm_laws hZ z) v).
exists (fun x => F (G x)); split; last exact dg.
exact (@norm_class_postcompose_linear R X Z H NX ZN ON hNX hZN hON A G F k bound hg).
Qed.
(** Source for [aer_second_symmetric]: Federer (1969), 3.1.11,
    p. 219, used in blueprint lt:new-codazzi. The four point
    estimate applies directly to the differential field D. *)
Theorem aer_second_symmetric (A : set X) (f : X -> Y) (D : X -> H)
    (a : X) (B : Hom X H) :
  (forall x, A x -> has_norm_differential NX NY A f x (D x)) ->
  has_norm_differential NX ON A D a B ->
  forall u v, B v u = B u v.
Proof.
move=> df db.
apply: (@norm_quadratic_second_remainder_symmetric R X Y NX NY hNX hNY f a B).
move=> e he.
have half : 0 < e/2 by rewrite divr_gt0 // ltr0n.
have [r [hr domain]] := norm_differential_interior db.
have [d [hd error]] := norm_differential_remainder db half.
pose t := Num.min r d / 3.
have hmin : 0 < Num.min r d by rewrite lt_min hr hd.
have ht : 0 < t by rewrite /t divr_gt0 // ltr0n.
have small : 2*t < r.
  have le : Num.min r d <= r by rewrite ge_min lexx.
  rewrite /t; lra.
have nearD : 2*t < d.
  have le : Num.min r d <= d by rewrite ge_min lexx orbT.
  rewrite /t; lra.
pose G x := D (a+x).
pose F x := f (a+x)-f a.
pose U := [set x | A (a+x)].
have local x : NX x < 2*t -> has_norm_differential NX NY U F x (G x).
  move=> hx; exact: (@norm_differential_translate R X Y NX NY A f a x (f a)
    (D (a+x)) (df _ (domain x (lt_trans hx small)))).
have diff x : NX x < 2*t -> forall w, NY ((G x-G 0-B x) w) <= (e/2)*NX x*NX w.
  move=> hx w; rewrite /G addr0.
  have le := error x (domain x (lt_trans hx small)) (lt_trans hx nearD).
  exact: (le_trans (norm_operator_bound (op _) w) (ler_wpM2r (real_seminorm_nonnegative hNX.1 w) le)).
have bound v : norm_bounded_linear NX NY (B v).
  exists (ON (B v)); split; first exact (norm_operator_nonnegative (op _)).
  exact (norm_operator_bound (op _)).
exists t; split=> // u v hu hv.
have h := @norm_second_difference_estimate R X Y NX NY hNX hNY U F G B
  (e/2) t (ltW half) ht local diff bound u v hu hv.
rewrite /F norm_second_difference_translate in h.
have eqn : 2*(e/2) = e by lra.
by rewrite eqn in h.
Qed.
Variable Z : lmodType R.
Variable NZ : Z -> R.
Hypothesis hNZ : is_real_norm NZ.

(** Source for [aer_class_apply]: blueprint lt:new-projection-field,
    item:lt:pf:class. Apply an operator field to a vector field. *)
Lemma aer_class_apply (W : set Z) (P : Z -> H) (g : Z -> X) k :
  norm_class hNZ hON W P k -> norm_class hNZ hNX W g k ->
  norm_class hNZ hNY W (fun x => P x (g x)) k.
Proof.
exact (@norm_class_bilinear R Z H X Y NZ ON NX NY hNZ hON hNX hNY W P g
  (fun L u => L u) k aer_evaluation_bound).
Qed.

(** Source for [aer_apply_differential]: blueprint lt:new-codazzi.
    The two terms are the two summands in Federer's product rule,
    3.1.11, p. 220. *)
Lemma aer_apply_differential (W : set Z) (P : Z -> H) (g : Z -> X)
    a (D : Hom Z H) (E : Hom Z X) :
  has_norm_differential NZ ON W P a D -> has_norm_differential NZ NX W g a E ->
  exists L : Hom Z Y, has_norm_differential NZ NY W (fun x => P x (g x)) a L /\
    forall u, L u = D u (g a) + P a (E u).
Proof.
move=> dp dg; have [bil [C [c0 high]]] := aer_evaluation_bound.
have diff := @norm_differential_bilinear_product R Z H X Y NZ ON NX NY
  hNZ hON hNX hNY (fun L u => L u) bil C W P g a D E c0 high dp dg.
by eexists; split; first exact diff.
Qed.

(** Source for [aer_fixed_differential]: blueprint lt:new-projection-field,
    eq:lt:pf:tangent. Hold the vector fixed in the preceding lemma. *)
Lemma aer_fixed_differential (W : set Z) (P : Z -> H) a (D : Hom Z H) (v : X) :
  has_norm_differential NZ ON W P a D ->
  exists L : Hom Z Y, has_norm_differential NZ NY W (fun x => P x v) a L /\
    forall u, L u = D u v.
Proof.
move=> dp.
have dc := @norm_differential_constant R Z X NZ NX hNZ hNX W a v
  (norm_differential_interior dp).
have [L [dl rule]] := aer_apply_differential dp dc.
exists L; split=> // u.
by rewrite rule hom_zeroE (lin0 (hom_linear (P a))) addr0.
Qed.
End OperatorCalculus.
