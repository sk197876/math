(** OpenAI (2026), Proposition 7.3. Pairs of operator fields *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneNormalization NormOperatorNormUP ContinuousOperatorUP
  NormRegularity NormRegularityDerivativeField NormRegularityLinearMaps NormRegularityBilinear
  NormBoundedBilinearUP ContinuousMultilinearUP ContinuousMultilinearSealed
  ContinuousMultilinearOne ContinuousMultilinearNorm
  NormSecondDifferenceUP NormSecondDifferenceEstimate NormSecondDifferenceSymmetry
  NormDifferentialBilinearProduct NormDifferentialLinear NormRegularityOperations.

From Federer Require Import LinearBasis NormClassOneUP NormFiniteLinearBound
  ContinuousOperatorNorm NormOperatorNorm NormClassOneLocalLipschitz.
From Federer Require Import ProductInnerPairRegularity ProductInnerDifferential
  NormDifferentialArithmetic NormOpenDomainLaws NormRegularityLinearMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedProduct.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation P := [the lmodType R of (X*Y)%type].
Local Notation i := (@product_first_injection_hom R X Y).
Local Notation j := (@product_second_injection_hom R X Y).


(** Source for [aer_glued_product_norm]: blueprint ce:center,
    eq:ce:geometry. Use the sum norm on pairs of operators. *)
Definition aer_glued_product_norm (z : P) := NX z.1+NY z.2.

Local Notation N := aer_glued_product_norm.

(** Source for [aer_glued_product_metric]: blueprint ce:center,
    eq:ce:geometry. Both terms vanish when their sum does. *)
Lemma aer_glued_product_metric : is_real_norm N.
Proof.
split.
  constructor.
  - by move=> [x y]; exact (addr_ge0 (real_seminorm_nonnegative gx.1 x)
      (real_seminorm_nonnegative gy.1 y)).
  - move=> c [x y]; change (NX (c*:x)+NY (c*:y) = `|c|*(NX x+NY y)).
    by rewrite (real_seminorm_scale gx.1) (real_seminorm_scale gy.1) mulrDr.
  move=> [x y] [u v].
  change (is_true (NX (x+u)+NY (y+v) <= NX x+NY y+(NX u+NY v))).
  rewrite addrACA.
  exact (lerD (real_seminorm_triangle gx.1 _ _) (real_seminorm_triangle gy.1 _ _)).
move=> [x y]; change (NX x+NY y = 0 -> (x,y) = 0)=> zero.
have xp := real_seminorm_nonnegative gx.1 x.
have yp := real_seminorm_nonnegative gy.1 y.
have ex : NX x = 0 by lra.
have ey : NY y = 0 by lra.
by rewrite (gx.2 _ ex) (gy.2 _ ey).
Qed.

Local Notation gp := aer_glued_product_metric.

(** Source for [aer_glued_first_inclusion]: blueprint ce:center,
    eq:ce:geometry. The first inclusion preserves the norm. *)
Lemma aer_glued_first_inclusion : norm_bounded_linear NX N i.
Proof.
exists 1; split=> // x.
change (is_true (NX x+NY 0 <= 1*NX x)).
by rewrite (real_seminorm_zero gy.1) addr0 mul1r.
Qed.

(** Source for [aer_glued_second_inclusion]: blueprint ce:center,
    eq:ce:geometry. The second inclusion preserves the norm. *)
Lemma aer_glued_second_inclusion : norm_bounded_linear NY N j.
Proof.
exists 1; split=> // y.
change (is_true (NX 0+NY y <= 1*NY y)).
by rewrite (real_seminorm_zero gx.1) add0r mul1r.
Qed.

(** Source for [aer_glued_product_class]: blueprint ce:center,
    eq:ce:geometry. Form the pair by adding the two inclusions. *)
Lemma aer_glued_product_class (Z : lmodType R) (NZ : Z -> R) (gz : is_real_norm NZ)
    (A : set Z) (f : Z -> X) (g : Z -> Y) k :
  norm_class gz gx A f k -> norm_class gz gy A g k ->
  norm_class gz gp A (fun x => (f x,g x)) k.
Proof.
move=> cf cg.
have eqn : (fun x => (f x,g x)) = (fun x => i (f x)+j (g x)).
  apply: funext=> x; change ((f x,g x) = (f x+0,0+g x)).
  by rewrite addr0 add0r.
rewrite eqn.
exact (norm_class_add
  (@norm_class_postcompose_linear R Z X P NZ NX N gz gx gp A f i k aer_glued_first_inclusion cf)
  (@norm_class_postcompose_linear R Z Y P NZ NY N gz gy gp A g j k aer_glued_second_inclusion cg)).
Qed.

(** Source for [aer_glued_product_differential]: blueprint ce:center,
    eq:ce:geometry. Differentiate the two components separately. *)
Lemma aer_glued_product_differential (Z : lmodType R) (NZ : Z -> R) (gz : is_real_norm NZ)
    (A : set Z) (f : Z -> X) (g : Z -> Y) a (L : Hom Z X) (M : Hom Z Y) :
  has_norm_differential NZ NX A f a L -> has_norm_differential NZ NY A g a M ->
  has_norm_differential NZ N A (fun x => (f x,g x)) a (product_pair_hom L M).
Proof.
move=> df dg.
have eqn : (fun x => (f x,g x)) = (fun x => i (f x)+j (g x)).
  apply: funext=> x; change ((f x,g x) = (f x+0,0+g x)).
  by rewrite addr0 add0r.
rewrite eqn; exact (norm_differential_add gp
  (@norm_differential_postcompose_linear R Z X P NZ NX N gz gx gp A f a L i
    aer_glued_first_inclusion df)
  (@norm_differential_postcompose_linear R Z Y P NZ NY N gz gy gp A g a M j
    aer_glued_second_inclusion dg)).
Qed.

(** Source for [aer_glued_product_projections]: blueprint ce:center,
    eq:ce:geometry. Each coordinate projection is a contraction. *)
Lemma aer_glued_product_projections k :
  norm_class gp gx setT (fun z : P => z.1) k /\
  norm_class gp gy setT (fun z : P => z.2) k.
Proof.
have full x : setT x -> norm_domain_interior N setT x by move=> _; exact: norm_full_domain_interior.
have left : exists L : Hom P X, forall z, L z = z.1.
  have ll : linear (fun z : P => z.1) by move=> c u v.
  by exists (@HomMap R P X (fun z => z.1) (introT (asboolP _) ll)).
have right : exists L : Hom P Y, forall z, L z = z.2.
  have ll : linear (fun z : P => z.2) by move=> c u v.
  by exists (@HomMap R P Y (fun z => z.2) (introT (asboolP _) ll)).
split.
- have [L law] := left.
  have bound : norm_bounded_linear N NX L.
    exists 1; split=> // z; rewrite mul1r law.
    by rewrite /N lerDl (real_seminorm_nonnegative gy.1 z.2).
  rewrite -[fun z : P => z.1](funext law); exact (norm_class_linear gp gx k full bound).
have [L law] := right.
have bound : norm_bounded_linear N NY L.
  exists 1; split=> // z; rewrite mul1r law.
  by rewrite /N lerDr (real_seminorm_nonnegative gx.1 z.1).
rewrite -[fun z : P => z.2](funext law); exact (norm_class_linear gp gy k full bound).
Qed.
End GluedProduct.
