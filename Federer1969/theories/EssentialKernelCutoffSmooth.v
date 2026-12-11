(** Federer (1969), 5.2.7, p. 542, comparison with 4.1.2:
    the smooth approximation used in differentiating a singular kernel. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormDifferentialUP NormOpenDomainLaws
  NormRegularity NormRegularityOperations NormRegularityLocal NormRegularityBilinear
  ScaledCutoffUP EssentialKernelHigherDilation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SmoothCutoff.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hScalar := (@scalar_absolute_value_norm R).
Local Notation punctured := (fun x:X=>is_true (x!=0)).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Variable K : X -> V.
Variable w : X -> R^o.
Variables t r C : R.

(** Source for [essential_kernel_cutoff_smooth]: Federer 5.2.7,
    p. 542, the smooth-kernel argument referred to 4.1.2. Multiplying
    by the complement of the cutoff of 3.1.23 kills the kernel on an
    entire neighbourhood of zero. The original smooth function is
    used on the overlapping punctured domain. *)
Theorem essential_kernel_cutoff_smooth :
  0<t -> 0<r -> is_scaled_annular_cutoff hN 0 t r w C ->
  norm_class_all_orders hN hNV punctured K ->
  norm_class_all_orders hN hNV setT (fun x=>(1-w x)*:K x).
Proof.
move=>ht hr hW hK k.
have hTR : 0<t*r := mulr_gt0 ht hr.
pose O := fun x:X=>is_true (N x<t*r).
have hO x : O x -> norm_domain_interior N O x.
  move=>hx; exists (t*r-N x); split; first by rewrite subr_gt0.
  move=>h hh.
  have hL := real_seminorm_triangle hN.1 x h.
  rewrite /O; lra.
have hOpen := @essential_kernel_punctured_interior R X N hN.
have hConst := @norm_class_constant R X R^o N (fun z:R^o=>`|z|) hN hScalar
  setT 1 k (fun x _=>norm_full_domain_interior N x).
have hScalarClass := norm_class_subtract hConst (scaled_cutoff_smooth hW k).
have hScalarPunctured := @norm_class_open_restriction R X R^o N (fun z:R^o=>`|z|) hN hScalar
  setT punctured (fun x=>1-w x) k (fun _ _=>Logic.I) hOpen hScalarClass.
have hProduct := @norm_class_scalar_product R X V N NV hN hNV punctured
  (fun x=>1-w x) K k hScalarPunctured (hK k).
apply: (@norm_class_local_representatives R X V N NV hN hNV
  setT (fun x=>(1-w x)*:K x) k)=>x _.
case: (eqVneq x 0)=>[->|hx].
- exists O,(fun _=>0); split; first by rewrite /O (real_seminorm_zero hN.1).
  split; first by move=>y _.
  split; first exact: (@norm_class_constant R X V N NV hN hNV O 0 k hO).
  move=>y hy.
  have hy' : N (y-0)<=t*r by rewrite subr0; exact: ltW hy.
  by rewrite (scaled_cutoff_inner hW hy') subrr scale0r.
- exists punctured,(fun x=>(1-w x)*:K x); by split=>//; split=>//; split.
Qed.

(** Source for [essential_kernel_cutoff_outside]: Federer 5.2.7,
    p. 542. Away from the small ball the regularized integrands and
    their original untruncated kernel values agree exactly. *)
Lemma essential_kernel_cutoff_outside :
  is_scaled_annular_cutoff hN 0 t r w C ->
  forall x, r<=N x -> (1-w x)*:K x=K x.
Proof.
move=>hW x hx.
have h := @scaled_cutoff_outer R X N hN 0 t r w C hW x.
by rewrite subr0 in h; rewrite (h hx) subr0 scale1r.
Qed.

(** Source for [essential_kernel_cutoff_value_error]: Federer 5.2.7,
    p. 542, the original kernel norm controls the error on the small
    ball. The cutoff in 3.1.23 takes values in [0,1]. *)
Lemma essential_kernel_cutoff_value_error :
  is_scaled_annular_cutoff hN 0 t r w C ->
  forall x, NV ((1-w x)*:K x-K x)<=NV (K x).
Proof.
move=>hW x.
have hEq : (1-w x)*:K x-K x=(-w x)*:K x.
  by rewrite scalerBl scale1r addrAC subrr add0r scaleNr.
rewrite hEq (real_seminorm_scale hNV.1) normrN.
have /andP [h0 h1] := scaled_cutoff_range hW x.
rewrite (ger0_norm h0).
have hScale := ler_wpM2r (real_seminorm_nonnegative hNV.1 (K x)) h1.
by rewrite mul1r in hScale.
Qed.
End SmoothCutoff.
