(** Menne (2012), Lemma 7.8, p. 42.
    Change variables in a smooth scalar test of the weak derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormDifferentialUP NormDifferentialLocal NormDifferentialChain NormAffineDilationDifferentials
  ContinuousMultilinearSealed NormRegularity EuclideanAffineImageGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AffineTests.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (@scalar_absolute_value_norm R).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation NR := (fun z : R^o => (`|z|)%R).
Variable (phi : X -> R^o).
Variables (c : R) (b : X).
Local Notation f := (fun x : X => c*:x+b).

Lemma menne_adjoint_affine_test_smooth :
  norm_class_all_orders GX GY setT phi ->
  norm_class_all_orders GX GY setT (fun x => phi (f x)).
Proof.
exact: (@norm_class_infinity_affine_dilation R X R^o NX NR GX GY
  (fun j => @ContinuousMultilinear.space R j X R^o NX NR GX GY)
  (fun j => @ContinuousMultilinear.evaluation R j X R^o NX NR GX GY)
  (fun j => @ContinuousMultilinear.norm R j X R^o NX NR GX GY)
  (fun j => @ContinuousMultilinear.laws R j X R^o NX NR GX GY) phi c b).
Qed.

Lemma menne_adjoint_affine_test_support (K : set T) :
  c != 0 -> compact K -> (forall x, ~K x -> phi x = 0) ->
  exists L : set T, compact L /\ (forall x, ~L x -> phi (f x) = 0).
Proof.
move=> hc hK hOff.
pose g (y : T) : T := (- (c^-1 *: b)) + c^-1 *: y.
have hG : cancel f g.
  move=> x.
  by rewrite /g scalerDr scalerA mulVf // scale1r addrCA addNr addr0.
exists (g @` K); split.
- exact: (@euclidean_affine_hom_compact_image R m m
    (c^-1 *: hom_of_linear (linear_id X)) (- (c^-1 *: b)) K hK).
- move=> x hx; apply: hOff=> h.
  apply: hx; exists (f x)=> //.
Qed.

Lemma menne_adjoint_affine_test_differential x (D : Hom X R^o) :
  has_norm_differential NX NR setT phi (f x) D ->
  has_norm_differential NX NR setT (fun y => phi (f y)) x (c*:D).
Proof.
move=> hD.
have h := @norm_differential_chain R X X R^o NX NX NR GX GX GY
  setT setT f phi x _ D (norm_affine_dilation_differential GX c b x) hD.
have hI : norm_domain_interior NX setT x.
  exists 1; split; first exact: ltr01.
  by move=> y hy.
have e : hom_comp D (c*:hom_of_linear (linear_id X)) = c*:D.
  apply: hom_ext=> v.
  by rewrite hom_compE !hom_scaleE /= linearZ.
rewrite -e.
exact: (norm_differential_restrict (fun _ _ => conj I I) hI h).
Qed.
End AffineTests.
