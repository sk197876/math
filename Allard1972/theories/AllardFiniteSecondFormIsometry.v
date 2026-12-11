(** Allard (1972), 2.5(1), p. 423. A change by an ambient linear
    isometry transports the normal-field identity defining the
    second fundamental form. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP
  NormDifferentialLocal NormDifferentialArithmetic NormDifferentialChain NormDifferentialLinear
  NormOpenDomainLaws NormLinearIsometryInverse ProductInnerDifferential TangentConeUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SecondFormIsometry.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation Tan := (norm_tangent_cone N).
Variables F G : Hom E E.
Hypotheses (GF : cancel F G) (FG : cancel G F).
Hypotheses (norm_F : forall v, N (F v) = N v) (pair_F : forall v w, P (F v) (F w) = P v w).

Lemma allard_2_5_1_tangent_linear_isometry (M : set E) a v :
  Tan (F @` M) (F a) (F v) <-> Tan M a v.
Proof.
have difference x : N (F x-F a) = N (x-a) by rewrite -(linB (hom_linear F)) norm_F.
have direction x r : N (r *: (F x-F a)-F v) = N (r *: (x-a)-v).
  by rewrite -(linB (hom_linear F) x a) -(linZ (hom_linear F)) -(linB (hom_linear F)) norm_F.
split=> tangent e e0.
- have [y [r [[x Mx <-] [r0 [near deviation]]]]] := tangent e e0.
  exists x, r; by rewrite -difference -direction.
- have [x [r [Mx [r0 [near deviation]]]]] := tangent e e0.
  by exists (F x), r; rewrite difference direction; split=> //; exists x.
Qed.

Theorem allard_2_5_1_second_form_pullback (M : set E) a (b : E -> E -> E) :
  @is_local_second_fundamental_form R n (F @` M) (F a) b ->
  @is_local_second_fundamental_form R n M a (fun v w => G (b (F v) (F w))).
Proof.
move=> [symmetric linear normal test].
have tangent x v : Tan M x v -> Tan (F @` M) (F x) (F v).
  exact: (allard_2_5_1_tangent_linear_isometry M x v).2.
have norm_G v : N (G v) = N v by rewrite -{2}(FG v) norm_F.
have pairing v w : P v (G w) = P (F v) w.
  by rewrite -(pair_F v (G w)) FG.
constructor.
- move=> v w Tv Tw.
  have equal : b (F v) (F w) = b (F w) (F v) := symmetric _ _ (tangent a _ Tv) (tangent a _ Tw).
  by change (G (b (F v) (F w)) = G (b (F w) (F v))); rewrite equal.
- move=> c v v' w Tv Tv' Tw.
  by rewrite (linD (hom_linear F)) (linZ (hom_linear F))
    (linear _ _ _ _ (tangent a _ Tv) (tangent a _ Tv') (tangent a _ Tw))
    (linD (hom_linear G)) (linZ (hom_linear G)).
- move=> v w u Tv Tw Tu; rewrite pairing.
  exact: normal (tangent a _ Tv) (tangent a _ Tw) (tangent a _ Tu).
- move=> W Z D v w vanishes derivative Tv Tw.
  pose V := G @^-1` W.
  pose Y := fun x => F (Z (G x)).
  have at_image : has_norm_differential N N W Z (G (F a)) D by rewrite GF.
  have interior_V : norm_domain_interior N V (F a).
    have [r [r0 ball]] := norm_differential_interior derivative.
    exists r; split=> // h near.
    change (W (G (F a+h))); rewrite (linD (hom_linear G)) GF.
    by apply: ball; rewrite norm_G.
  have derivative_G : has_norm_differential N N V G (F a) G.
    exact: (@norm_differential_linear R E E N N hN hN V (F a) G interior_V
      (@norm_linear_isometry_bounded R E E N N G norm_G)).
  have restricted := @norm_differential_compose_on R E E E N N N hN hN hN V W G Z
    (F a) G D (fun _ hx => hx) derivative_G at_image.
  have derivative_Y : has_norm_differential N N V Y (F a) (hom_comp F (hom_comp D G)).
    exact: (@norm_differential_postcompose_linear R E E E N N N hN hN hN V _ (F a)
      (hom_comp D G) F (@norm_linear_isometry_bounded R E E N N F norm_F) restricted).
  have normal_Y x u : (F @` M) x -> V x -> Tan (F @` M) x u -> P u (Y x) = 0.
    move=> [y My <-] Vx Tx.
    have Tu : Tan M y (G u).
      apply: (allard_2_5_1_tangent_linear_isometry M y (G u)).1.
      by rewrite FG.
    have Wy : W y.
      change (W (G (F y))) in Vx.
      by rewrite GF in Vx.
    by rewrite /Y GF -{1}(FG u) pair_F; exact: vanishes y (G u) My Wy Tu.
  have identity := test V Y _ (F v) (F w) normal_Y derivative_Y (tangent a _ Tv) (tangent a _ Tw).
  rewrite !hom_compE /Y !GF pair_F in identity.
  by rewrite -(pair_F (G (b (F v) (F w))) (Z a)) FG.
Qed.

End SecondFormIsometry.
