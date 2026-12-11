(** Federer (1969), 5.2.9, p. 545: the radial factors |x|^lambda and
    log|x| in the formula
      K(x) = |x|^lambda [ int phi(w_1) T(<w,R(x)>) dH^(m-1) w
               + log|x| int psi(w_1) T(<w,R(x)>) dH^(m-1) w ]
    are of class infinity on R^m - {0}. The scalar logarithm is of
    class infinity on the positive reals by the class criterion of
    3.1.11, p. 221, since its derivative is the reciprocal. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals lra.
From Federer Require Import Hom TensorUP RealNormUP NormDifferentialUP
  NormDifferentialLocal NormClassOneUP NormClassOneLaws ContinuousMultilinearUP
  ContinuousMultilinearNorm ContinuousMultilinearOne ContinuousMultilinearScalar
  ContinuousMultilinearSealed NormHigherDifferentialUP
  NormHigherDifferentialFirst NormClassHigherUP NormClassHigherFromDerivative
  NormRegularity NormRegularityOperations NormRegularityLinearMaps
  RealExponentialSealed RealExponentialSmooth RealLogarithmDifferential
  RealPower ScalarNormalizationRegularity InnerProductUP InnerNorm
  InnerNormalizationSmooth HilbertFormCompactness EssentialKernelHigherDilation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ScalarSuccessor.
Variable R : realType.
Variable Y : lmodType R.
Variable NY : Y -> R.
Hypothesis hNY : is_real_norm NY.
Local Notation NR := (fun t : R^o => `|t|).
Local Notation hNR := (scalar_absolute_value_norm R).
Local Notation Z :=
  (fun j => @ContinuousMultilinear.space R j R^o Y NR NY hNR hNY).
Local Notation ez :=
  (fun j => @ContinuousMultilinear.evaluation R j R^o Y NR NY hNR hNY).
Local Notation ZN :=
  (fun j => @ContinuousMultilinear.norm R j R^o Y NR NY hNR hNY).
Local Notation hZ :=
  (fun j => @ContinuousMultilinear.laws R j R^o Y NR NY hNR hNY).
Local Notation hN1 := (continuous_multilinear_norm_is_norm hNY (hZ 1%N)).

(** Source for [scalar_class_successor]: Federer 3.1.11, p. 221,
    for a real source. If f'(a) = g(a) at every point a of an open set
    A and g is of class k on A, then f is of class k+1 on A. *)
Lemma scalar_class_successor (A : R -> Prop) (f g : R -> Y) k :
  (forall a, A a -> exists L : Hom R^o Y,
    has_norm_differential NR NY A f a L /\ forall t, L t = t *: g a) ->
  norm_class hNR hNY A g k -> norm_class hNR hNY A f k.+1.
Proof.
move=> hf hg.
have [J [hJ1 [_ hJn]]] := @continuous_multilinear_scalar_identification R 1%N Y
  (Z 1%N) NY hNY (@ez 1%N) (@ZN 1%N) (hZ 1%N).
have hJe u y : @ez 1%N u (J y) = (\prod_(i < 1) u i) *: y.
  by rewrite (continuous_multilinear_scalar_evaluation (hZ 1%N)) hJ1.
have hJb : norm_bounded_linear NY (@ZN 1%N) J.
  exists 1; split; first exact: ler01.
  by move=> y; rewrite hJn mul1r.
pose G a := J (g a).
have hexL a : exists L : Hom R^o Y, A a -> has_norm_differential NR NY A f a L.
  case: (pselect (A a))=> [ha|ha].
  - have [L [hL _]] := hf a ha; by exists L.
  - exists 0; by move=> /ha.
have [D hD] := choice hexL.
have hZero := @norm_everywhere_differentiable_class_zero R R^o Y NR NY hNY
  A f D hD.
have hG : norm_class hNR hN1 A G k.
  exact: (@norm_class_postcompose_linear R R^o Y (Z 1%N) NR NY (@ZN 1%N)
    hNR hNY hN1 A g J k hJb hg).
pose W j := @ContinuousMultilinear.space R j R^o (Z 1%N) NR (@ZN 1%N) hNR hN1.
pose ew j := @ContinuousMultilinear.evaluation R j R^o (Z 1%N) NR (@ZN 1%N)
  hNR hN1.
pose WN j := @ContinuousMultilinear.norm R j R^o (Z 1%N) NR (@ZN 1%N) hNR hN1.
pose hW j := @ContinuousMultilinear.laws R j R^o (Z 1%N) NR (@ZN 1%N) hNR hN1.
have hHigher a (ha : A a) :
    has_norm_higher_differential NR ez ZN A f 1%N a (G a).
  apply: (@norm_higher_differential_first R R^o Y NR NY hNR hNY Z ez ZN hZ
    A f a (G a)).2.
  have [L [hL hLe]] := hf a ha.
  have hOp : @continuous_multilinear_one_operator R R^o Y (Z 1%N) NR NY
      (@ez 1%N) (@ZN 1%N) (hZ 1%N) (G a) = L.
    apply: hom_ext=> t.
    change (@ez 1%N [ffun _ : 'I_1 => t] (J (g a)) = L t).
    by rewrite hJe big_ord1 ffunE hLe.
  by rewrite hOp.
exact: (@norm_class_higher_first_field_iff R k R^o Y NR NY hNR hNY
  Z ez ZN hZ W ew WN hW A f G hZero hHigher).2 hG.
Qed.
End ScalarSuccessor.

Section RadialSmooth.
Variable R : realType.
Local Notation NR := (fun t : R^o => `|t|).
Local Notation hNR := (scalar_absolute_value_norm R).
Local Notation log := (@RealExponential.logarithm R).
Local Notation exp := (@RealExponential.exponential R).

(** Source for [positive_reals_interior]: the positive reals form an
    open set, as used for the logarithm in Federer 5.2.9, p. 545. *)
Lemma positive_reals_interior (a : R) :
  0 < a -> norm_domain_interior NR (fun t : R^o => 0 < t) a.
Proof.
move=> ha; exists a; split=> // h hh.
change (0 < a + h).
have hle : - h <= `|h| by rewrite -normrN ler_norm.
have hh' : `|h| < a := hh.
lra.
Qed.

(** Source for [logarithm_norm_class]: the logarithm is of class
    infinity on the positive reals; its derivative is the reciprocal,
    which is of class infinity there (3.1.11, p. 223). Supporting
    Federer 5.2.9, p. 545. *)
Lemma logarithm_norm_class k :
  norm_class hNR hNR (fun t : R^o => 0 < t) (fun t : R^o => (log t : R^o)) k.
Proof.
have hDiff a : 0 < a -> exists L : Hom R^o R^o,
    has_norm_differential NR NR (fun t : R^o => 0 < t)
      (fun t : R^o => (log t : R^o)) a L /\ forall t, L t = t *: (a^-1 : R^o).
  move=> ha; exists (real_logarithm_linear_term a); split.
  - have hL := real_logarithm_differential ha.
    exact: (norm_differential_restrict (fun _ _ => Logic.I)
      (positive_reals_interior ha) hL).
  - by move=> t; rewrite /real_logarithm_linear_term /= mulrC.
have hOpen a : 0 < a -> norm_domain_interior NR (fun t : R^o => 0 < t) a.
  exact: positive_reals_interior.
have hRec j : norm_class hNR hNR (fun t : R^o => 0 < t)
    (fun t : R^o => (t^-1 : R^o)) j.
  apply: (@norm_class_open_restriction R R^o R^o NR NR hNR hNR
    (fun t : R^o => t != 0) (fun t : R^o => 0 < t) _ j _ hOpen
    (scalar_reciprocal_norm_class R j)).
  by move=> t ht; rewrite gt_eqF.
case: k=> [|k].
- have hS := @scalar_class_successor R R^o NR hNR (fun t : R^o => 0 < t)
    (fun t : R^o => (log t : R^o)) (fun t : R^o => (t^-1 : R^o)) 0%N hDiff
    (hRec 0%N).
  apply/norm_class_zeroP; exact: (norm_class_continuous hS).
- exact: (@scalar_class_successor R R^o NR hNR (fun t : R^o => 0 < t)
    (fun t : R^o => (log t : R^o)) (fun t : R^o => (t^-1 : R^o)) k hDiff
    (hRec k)).
Qed.

(** Source for [exponential_norm_class]: the exponential is of
    class infinity, Federer 3.1.11, p. 223. *)
Lemma exponential_norm_class k :
  norm_class hNR hNR (fun _ => True) (fun t : R^o => (exp t : R^o)) k.
Proof.
exact: (@real_exponential_class_infinity R
  (fun j => @ContinuousMultilinear.space R j R^o R^o NR NR hNR hNR)
  (fun j => @ContinuousMultilinear.evaluation R j R^o R^o NR NR hNR hNR)
  (fun j => @ContinuousMultilinear.norm R j R^o R^o NR NR hNR hNR)
  (fun j => @ContinuousMultilinear.laws R j R^o R^o NR NR hNR hNR) k).
Qed.

Variable X : lmodType R.
Variable B : X -> X -> R.
Hypothesis hB : is_inner_product B.
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation punctured := (fun x : X => is_true (x != 0)).

(** Source for [radial_norm_class]: x |-> |x| is of class infinity
    on X - {0}, supporting Federer 5.2.9, p. 545. *)
Lemma radial_norm_class k :
  norm_class hN hNR punctured (fun x => (N x : R^o)) k.
Proof.
have hOpen x : punctured x -> norm_domain_interior N punctured x.
  exact: (essential_kernel_punctured_interior hN).
have hId := @norm_class_linear R X X N N hN hN punctured
  (hom_of_linear (linear_id X)) k hOpen.
have hBound : norm_bounded_linear N N (hom_of_linear (linear_id X)).
  exists 1; split; first exact: ler01.
  by move=> x; rewrite hom_of_linearE mul1r.
have hI := hId hBound.
have hE : forall x, punctured x -> hom_of_linear (linear_id X) x = x.
  by move=> x _; rewrite hom_of_linearE.
have hI' := norm_class_domain_agreement hE hI.
exact: (inner_norm_nonzero_norm_class hI').
Qed.

(** Source for [radial_logarithm_norm_class]: x |-> log|x| is of
    class infinity on X - {0}, Federer 5.2.9, p. 545. *)
Lemma radial_logarithm_norm_class k :
  norm_class hN hNR punctured (fun x => (log (N x) : R^o)) k.
Proof.
apply: (@norm_class_compose_on R X R^o R^o N NR NR hN hNR hNR punctured
  (fun t : R^o => 0 < t) (fun x => (N x : R^o)) (fun t : R^o => (log t : R^o))
  k _ (radial_norm_class k) (logarithm_norm_class k)).
by move=> x hx; rewrite (inner_norm_gt0 hB).
Qed.

(** Source for [radial_power_norm_class]: x |-> |x|^lambda is of
    class infinity on X - {0}, Federer 5.2.9, p. 545. *)
Lemma radial_power_norm_class (lambda : R) k :
  norm_class hN hNR punctured (fun x => (real_power (N x) lambda : R^o)) k.
Proof.
have hScaled := norm_class_scale lambda (radial_logarithm_norm_class k).
have hExp := @norm_class_compose_on R X R^o R^o N NR NR hN hNR hNR punctured
  (fun _ => True) _ (fun t : R^o => (exp t : R^o)) k (fun _ _ => Logic.I)
  hScaled (exponential_norm_class k).
apply: (norm_class_domain_agreement _ hExp)=> x hx.
rewrite /real_power.
have hNx : N x != 0 by rewrite (inner_norm_eq0 hB).
by rewrite (negbTE hNx).
Qed.
End RadialSmooth.
