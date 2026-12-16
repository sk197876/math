(** MK2, Remark 4.2. A continuous coefficient multiplying
    a differentiable factor that vanishes at the base point
    contributes its base value to the differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP NormClassOneUP
  NormDifferentialLocal NormDifferentialLinear NormBilinearDifferentialAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightZeroFactorDifferential.
Variables (R : realType) (X U V W : lmodType R).
Variables (NX : X->R) (NU : U->R) (NV : V->R) (NW : W->R).
Hypotheses (hNX : is_real_norm NX) (hNU : is_real_norm NU) (hNV : is_real_norm NV) (hNW : is_real_norm NW).

Lemma mk2_differential_bilinear_vanishing_right (B : U->V->W) (hB : @TensorUP.bilinear R U V W B)
    (C : R) (A : set X) (f : X->U) (g : X->V) a (L : Hom X V) :
  0<=C -> (forall u v, NW (B u v)<=C*(NU u*NV v)) ->
  A a -> norm_class_zero NX NU A f -> has_norm_differential NX NV A g a L -> g a = 0 ->
  has_norm_differential NX NW A (fun x=>B (f x) (g x)) a
    (norm_bilinear_product_linear_term hB (f a) (g a) 0 L).
Proof.
move=> hC hBd ha hf hg hga.
constructor; first exact: norm_differential_interior hg.
- exact (@norm_bilinear_product_linear_bound R X U V W NX NU NV NW hNU hNV hNW B hB C
    (f a) (g a) 0 L hC hBd (@norm_bounded_linear_zero R X U NX NU hNU) (norm_differential_bounded hg)).
- move=> e he.
  have [K [hK [r [hr hInc]]]] := norm_differential_increment_bound hNV hg.
  have hFa := real_seminorm_nonnegative hNU.1 (f a).
  pose S := C*(K+NU (f a))+1.
  have hS : 0<S by rewrite /S; nra.
  pose p := e/S.
  have hp : 0<p by rewrite /p divr_gt0.
  have [s [hs hCont]] := (hf a ha).2 p hp.
  have [t [ht hRem]] := norm_differential_remainder hg hp.
  exists (Num.min r (Num.min s t)); split; first by rewrite !lt_min hr hs ht.
  move=> h hAh; rewrite !lt_min=> /andP [hrh /andP [hsh hth]].
  have hIn := hInc h hAh hrh; rewrite hga subr0 in hIn.
  have hRe := hRem h hAh hth; rewrite hga subr0 in hRe.
  have hCo := ltW (hCont h hAh hsh).
  have hH := real_seminorm_nonnegative hNX.1 h.
  change (is_true (NW (B (f (a+h)) (g (a+h)) - B (f a) (g a) -
    (B ((0 : Hom X U) h) (g a) + B (f a) (L h))) <= e*NX h)).
  rewrite hga hom_zeroE (bil0l hB) (bil0r hB) add0r subr0.
  have hSplit : B (f (a+h)) (g (a+h))-B (f a) (L h) =
      B (f (a+h)-f a) (g (a+h))+B (f a) (g (a+h)-L h).
    by rewrite (bilBl hB) (bilBr hB) addrA subrK.
  rewrite hSplit; apply: le_trans (real_seminorm_triangle hNW.1 _ _) _.
  have hFirst := le_trans (hBd (f (a+h)-f a) (g (a+h)))
    (ler_wpM2l hC (ler_pM (real_seminorm_nonnegative hNU.1 _) (real_seminorm_nonnegative hNV.1 _) hCo hIn)).
  have hSecond := le_trans (hBd (f a) (g (a+h)-L h))
    (ler_wpM2l hC (ler_wpM2l hFa hRe)).
  apply: le_trans (lerD hFirst hSecond) _.
  have hSE : p*S=e by rewrite /p divfK // gt_eqF.
  rewrite /S in hSE.
  nra.
Qed.
End HeightZeroFactorDifferential.
