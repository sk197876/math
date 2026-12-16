(** Menne (2013), Lemma 3.21, p. 742. The scalar cut-off evaluated
    on a squared radial argument is smooth on the whole Hilbert
    space. There are open plateaux about the inner and outer closed
    sets in the source proof. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals lra ring.
From Federer Require Import GrassmannAbbreviations InnerProductUP InnerNorm HilbertFormCompactness Hom
  RealNormUP NormDifferentialUP NormOpenDomainLaws NormRegularity NormRegularityOperations
  NormClassInfinityQuadratic NormBoundedBilinearUP ContinuousMultilinearSealed
  InnerSmoothUnitBump NormUnitBumpUP ScalarUnitCutoffUP ScalarUnitCutoffSealed
  ScalarUnitCutoffSmooth NormAffineDilationDifferentials.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section RadialProfile.
Variable R : realType.
Variable H : lmodType R.
Variable B : H -> H -> R.
Hypothesis hB : is_inner_product B.
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation S := (fun t : R^o => `|t|).
Local Notation hS := (scalar_absolute_value_norm R).
Local Notation E k := (@ContinuousMultilinear.space R k H R^o N S hN hS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N S hN hS).
Local Notation EN := (fun j => @ContinuousMultilinear.norm R j H R^o N S hN hS).
Local Notation hE := (fun j => @ContinuousMultilinear.laws R j H R^o N S hN hS).

(** Source for [menne_taylor_cutoff_profile]: Menne (2013), Lemma 3.21.
    At normalized radius t the scalar factor is psi(4t² - 2).
    Its plateaux include [0,1/2] and [1,infinity) in their interiors. *)
Definition menne_taylor_cutoff_profile (x : H) : R :=
  @ScalarUnitCutoff.value R (B x x - 2).

(** Source for [menne_taylor_cutoff_profile_inner]: Menne (2013),
    Lemma 3.21, the unit profile has an open inner plateau. *)
Lemma menne_taylor_cutoff_profile_inner x :
  N x < 5 / 4 -> menne_taylor_cutoff_profile x = 1.
Proof.
move=> hx; apply: (scalar_unit_cutoff_lower (@ScalarUnitCutoff.laws R)).
rewrite -(inner_norm_sqr hB x).
have hn := inner_norm_nonnegative hB x.
nra.
Qed.

(** Source for [menne_taylor_cutoff_profile_outer]: Menne (2013),
    Lemma 3.21, the unit profile has an open outer plateau. *)
Lemma menne_taylor_cutoff_profile_outer x :
  7 / 4 < N x -> menne_taylor_cutoff_profile x = 0.
Proof.
move=> hx; apply: (scalar_unit_cutoff_upper (@ScalarUnitCutoff.laws R)).
rewrite -(inner_norm_sqr hB x).
have hn := inner_norm_nonnegative hB x.
nra.
Qed.

(** Source for [menne_taylor_cutoff_profile_smooth]: Menne (2013),
    Lemma 3.21. The squared norm is a smooth quadratic, including at the centre. *)
Lemma menne_taylor_cutoff_profile_smooth :
  norm_class_all_orders hN hS (fun _ => True) menne_taylor_cutoff_profile.
Proof.
have hopen x (_ : True) : norm_domain_interior N (fun _ => True) x.
  exact: norm_full_domain_interior.
have hBspec := inner_product_squared_norm_specification hB.
have hQuad := @norm_class_infinity_quadratic R H R^o N S hN hS
  (fun j => E j) ev EN hE (fun _ => True) B hopen hBspec.1.
move=> k.
have hconst := @norm_class_constant R H R^o N S hN hS
  (fun _ => True) (-2) k hopen.
have hProfile := norm_class_add (hQuad k) hconst.
have hScalar := @scalar_unit_cutoff_class_infinity R
  (fun j => @ContinuousMultilinear.space R j R^o R^o S S hS hS)
  (fun j => @ContinuousMultilinear.evaluation R j R^o R^o S S hS hS)
  (fun j => @ContinuousMultilinear.norm R j R^o R^o S S hS hS)
  (fun j => @ContinuousMultilinear.laws R j R^o R^o S S hS hS) k.
apply: (@norm_class_open_restriction R H R^o N S hN hS
  (fun _ => True /\ True) (fun _ => True) _ k).
- by move=> x _; split.
- exact: hopen.
exact: (norm_class_composition hProfile hScalar).
Qed.

(** Source for [menne_taylor_cutoff]: Menne (2013), Lemma 3.21,
    the profile at distance |x-a| divided by delta. *)
Definition menne_taylor_cutoff (a : H) (delta : R) x : R :=
  menne_taylor_cutoff_profile ((2 / delta) *: (x - a)).

(** Source for [menne_taylor_cutoff_smooth]: Menne (2013), Lemma 3.21,
    translation and dilation of the unit profile preserve smoothness. *)
Lemma menne_taylor_cutoff_smooth a delta :
  norm_class_all_orders hN hS (fun _ => True) (menne_taylor_cutoff a delta).
Proof.
have he : menne_taylor_cutoff a delta =
    (fun x => menne_taylor_cutoff_profile ((2 / delta) *: x + (-(2 / delta)) *: a)).
  apply: funext=> x; by rewrite /menne_taylor_cutoff scalerBr scaleNr.
rewrite he.
exact: (@norm_class_infinity_affine_dilation R H R^o N S hN hS
  (fun j => E j) ev EN hE menne_taylor_cutoff_profile
  (2 / delta) ((-(2 / delta)) *: a) menne_taylor_cutoff_profile_smooth).
Qed.

(** Source for [menne_taylor_cutoff_inner]: Menne (2013), Lemma 3.21.
    The open ball of radius 5 delta / 8 contains the inner closed ball. *)
Lemma menne_taylor_cutoff_inner a delta x :
  0 < delta -> N (x-a) < 5 * delta / 8 -> menne_taylor_cutoff a delta x = 1.
Proof.
move=> hd hx; apply: menne_taylor_cutoff_profile_inner.
rewrite inner_normZ (ger0_norm (divr_ge0 (ler0n R 2) (ltW hd))).
have h2 : (0 : R) < 2 by exact: ltr0n.
rewrite mulrAC (ltr_pdivrMr _ _ hd) [2 * N (x-a)]mulrC -(ltr_pdivlMr _ _ h2).
have he : 5 / 4 * delta / 2 = 5 * delta / 8.
  have h4 : (4 : R) != 0 by rewrite pnatr_eq0.
  have h8 : (8 : R) != 0 by rewrite pnatr_eq0.
  by field.
by rewrite he.
Qed.

(** Source for [menne_taylor_cutoff_outer]: Menne (2013), Lemma 3.21.
    The cut-off vanishes on an open neighbourhood of the outer closed set. *)
Lemma menne_taylor_cutoff_outer a delta x :
  0 < delta -> 7 * delta / 8 < N (x-a) -> menne_taylor_cutoff a delta x = 0.
Proof.
move=> hd hx; apply: menne_taylor_cutoff_profile_outer.
rewrite inner_normZ (ger0_norm (divr_ge0 (ler0n R 2) (ltW hd))).
have h2 : (0 : R) < 2 by exact: ltr0n.
rewrite mulrAC (ltr_pdivlMr _ _ hd) [2 * N (x-a)]mulrC -(ltr_pdivrMr _ _ h2).
have he : 7 / 4 * delta / 2 = 7 * delta / 8.
  have h4 : (4 : R) != 0 by rewrite pnatr_eq0.
  have h8 : (8 : R) != 0 by rewrite pnatr_eq0.
  by field.
by rewrite he.
Qed.
End RadialProfile.
