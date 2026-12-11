(** Federer (1969), 5.2.7, p. 542, comparison with 4.1.2:
    a fixed outer cutoff preserves the kernel on a prescribed ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormDifferentialLocalAgreement
  NormDifferentialLocal NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityBilinear
  NormClassOneDirectionalField
  SmoothCompactSet MetricClosedBalls EuclideanNormClosedBalls ScaledCutoffUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelOuterCutoff.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation T := (real_norm_metric_space hN).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Variable f : X -> V.
Variable D : X -> Hom X V.
Variable phi : X -> R^o.
Variables t r C : R.
Local Notation F := (fun x=>phi x*:f x).

(** Source for [essential_kernel_outer_cutoff]: Federer 5.2.7,
    p. 542, local differentiation using the compact convolution in
    4.1.2. The original input support fixes one exterior radius on
    a neighbourhood of the evaluation point. A cutoff of 3.1.23
    on that radius leaves all first differential values there intact. *)
Theorem essential_kernel_outer_cutoff :
  is_scaled_annular_cutoff hN 0 t r phi C ->
  norm_class_all_orders hN hNV setT f ->
  (forall x, has_norm_differential N NV setT f x (D x)) ->
  norm_class_all_orders hN hNV setT F /\
  (forall x, r<N x -> F x=0) /\
  exists A:X->Hom X V,
    (forall x, has_norm_differential N NV setT F x (A x)) /\
    (forall x, r<N x -> A x=0) /\
    forall x, N x<t*r -> F x=f x /\ A x=D x.
Proof.
move=>hPhi hSmooth hD.
have hClass k := @norm_class_scalar_product R X V N NV hN hNV setT phi f k
  (scaled_cutoff_smooth hPhi k) (hSmooth k).
have hOff x : r<N x -> F x=0.
  move=>hx.
  have hx' : r<=N (x-0) by rewrite subr0; exact: ltW hx.
  by rewrite (scaled_cutoff_outer hPhi hx') scale0r.
split; first exact hClass.
split; first exact hOff.
have [A hA] := (norm_class_firstP hN hNV setT F).1 (hClass 1%N).
have hAt x : has_norm_differential N NV setT F x (A x) := norm_class_one_differential hA Logic.I.
pose S := @metric_closed_ball R T 0 r.
pose K := @Build_smooth_compact_set R X N hN setT S (fun _ _=>Logic.I)
  (@euclidean_norm_closed_ball_compact R m 0 r).
have hOutside x : ~S x -> F x=0.
  move=>hx; apply: hOff; rewrite ltNge; apply/negP=>hSmall; apply: hx.
  change (is_true (N (0-x)<=r)).
  by rewrite sub0r (real_seminorm_negate hN.1).
have hFar x : r<N x -> ~S x.
  move=>hx hL; change (is_true (N (0-x)<=r)) in hL.
  by move:hL; rewrite sub0r (real_seminorm_negate hN.1) (lt_geF hx).
have hDOff x (hx:r<N x) : A x=0.
  exact: (@norm_differential_zero_off_compact R X V N NV hN hNV K F A hOutside hAt x (hFar x hx)).
exists A; split; first exact hAt.
split; first exact hDOff.
have hValue y : N y<t*r -> F y=f y.
  move=>hy; have hy' : N (y-0)<=t*r by rewrite subr0; exact: ltW hy.
  by rewrite (scaled_cutoff_inner hPhi hy') scale1r.
move=>x hx; split; first exact: hValue hx.
have hR : 0<t*r-N x by rewrite subr_gt0.
have hSame h (hh:N h<t*r-N x) (_:True) : f (x+h)=F (x+h).
  symmetry; apply: hValue.
  have hTri := real_seminorm_triangle hN.1 x h.
  lra.
have hLocal := @norm_differential_local_agreement R X V N NV hN
  setT setT f F x (D x) (t*r-N x) hR (fun _ _=>iff_refl True) hSame (hD x).
exact (@norm_differential_unique R X V N NV hN hNV setT F x (A x) (D x) (hAt x) hLocal).
Qed.
End KernelOuterCutoff.
