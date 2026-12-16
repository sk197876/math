(** Menne (2013), Lemma 3.21, p. 742. The derivatives of the
    normalized radial cutoff have finite uniform bounds. Translation
    and dilation give their exact inverse-radius scaling. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra.
From Federer Require Import Hom TensorUP LinearBasis InnerProductUP
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP
  NormCompactSupportHigherBound ContinuousMultilinearUP ContinuousMultilinearNorm
  ContinuousMultilinearSealed NormHigherDifferentialUP NormAffineDilationDifferentials
  FiniteNormMetricCompactness.
From Menne2013 Require Import TaylorCutoffProfile.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Bounds.
Variable R : realType.
Variable H : lmodType R.
Variable B : H -> H -> R.
Hypothesis hB : is_inner_product B.
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).

(** Source for [menne_taylor_cutoff_profile_bounds]: Menne (2013),
    Lemma 3.21. Continuous derivatives of the fixed compactly
    supported radial profile have finite bounds. *)
Theorem menne_taylor_cutoff_profile_bounds n (e : 'I_n -> H) (he : is_basis e) j :
  exists (A : H -> Z j) (C : R),
    0 < C /\
    (forall x, has_norm_higher_differential N ev ZN (fun _=>True)
      (menne_taylor_cutoff_profile B) j x (A x)) /\
    forall x, ZN j (A x) <= C.
Proof.
pose K := [set x : H | N x <= 2].
have hK := @finite_norm_metric_ball_compact R H N hN n e he 2.
have hz x : ~K x -> menne_taylor_cutoff_profile B x = 0.
  move=> hx; apply: menne_taylor_cutoff_profile_outer.
  have hN2 : 2 < N x by rewrite ltNge; exact/negP.
  have hlt : (7 : R) / 4 < 2.
    rewrite (ltr_pdivrMr _ _ (ltr0n R 4)); nra.
  exact: lt_trans hlt hN2.
have [A [C [hA [hC [hbound _]]]]] :=
  @norm_compact_support_higher_differential_bound R H R^o N NS hN hNS
  Z ev ZN hZ K (menne_taylor_cutoff_profile B) j hK hz
  (@menne_taylor_cutoff_profile_smooth R H B hB j).
by exists A,C.
Qed.

(** Source for [menne_taylor_cutoff_scaled_bounds]: Menne (2013),
    Lemma 3.21. The normalized derivative bound scales as (2/delta)^j. *)
Theorem menne_taylor_cutoff_scaled_bounds n (e : 'I_n -> H) (he : is_basis e) j :
  exists C : R, 0 < C /\
    forall a delta, 0 < delta ->
    exists A : H -> Z j,
      (forall x, has_norm_higher_differential N ev ZN (fun _=>True)
        (menne_taylor_cutoff B a delta) j x (A x)) /\
      forall x, ZN j (A x) <= (2/delta)^+j * C.
Proof.
have [D [C [hC [hD hBound]]]] := @menne_taylor_cutoff_profile_bounds n e he j.
exists C; split; first exact hC.
move=> a delta hd.
pose c := (2 : R)/delta.
pose T x := c *: x + (-c) *: a.
have hT x : T x = c *: (x-a) by rewrite /T scalerBr scaleNr.
have heq : menne_taylor_cutoff B a delta = (fun x => menne_taylor_cutoff_profile B (T x)).
  apply: funext=> x; by rewrite hT.
exists (fun x => c^+j *: D (T x)); split.
- move=> x; rewrite heq.
  exact: (@norm_higher_differential_affine_dilation R H R^o N NS hN hNS
    Z ev ZN hZ (menne_taylor_cutoff_profile B) c ((-c) *: a) j D hD x).
- move=> x.
  have hN' := continuous_multilinear_norm_is_norm hNS (hZ j).
  have hc : 0 <= c by exact: divr_ge0 (ler0n R 2) (ltW hd).
  rewrite (real_seminorm_scale hN'.1) (ger0_norm (exprn_ge0 j hc)).
  change (c^+j * ZN j (D (T x)) <= c^+j * C).
  exact: (@ler_wpM2l R (c^+j) (exprn_ge0 j hc) _ _ (hBound (T x))).
Qed.
End Bounds.
