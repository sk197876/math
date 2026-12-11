(** Federer (1969), 5.2.7, p. 542, comparison with 4.1.2:
    the first differential of the smooth kernel approximation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormDifferentialUP NormOpenDomainLaws
  NormDifferentialLinear NormDifferentialLocal NormDifferentialLocalAgreement
  NormDifferentialSubtraction NormDifferentialScalarProduct NormDifferentialDirectional
  NormClassOneUP NormRegularity ScaledCutoffUP EssentialKernelHigherDilation
  EssentialKernelCutoffSmooth.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelCutoffDifferential.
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
Variables (K:X->V) (D:X->Hom X V).
Variable w : X -> R^o.
Variables t r C : R.
Local Notation cut := (fun x=>(1-w x)*:K x).

(** Source for [essential_kernel_cutoff_differential_error]: Federer
    5.2.7, p. 542, the derivative passage justified by comparison
    with 4.1.2. The differential of the truncated kernel agrees
    with the original one outside the cutoff ball. On that ball
    its error is bounded by the original derivative and the original
    kernel norm times the cutoff derivative bound of 3.1.23. *)
Theorem essential_kernel_cutoff_differential_error :
  0<t -> 0<r -> 0<=C -> is_scaled_annular_cutoff hN 0 t r w C ->
  norm_class_all_orders hN hNV punctured K ->
  (forall x, punctured x -> has_norm_differential N NV punctured K x (D x)) ->
  exists A:X->Hom X V,
    (forall x, has_norm_differential N NV setT cut x (A x)) /\
    (forall x, r<N x -> A x=D x) /\
    forall x v, NV ((A x-D x) v)<=NV (D x v)+((C/r)*N v)*NV (K x).
Proof.
move=>ht hr hC hW hK hD.
have hTR : 0<t*r := mulr_gt0 ht hr.
have hCut := @essential_kernel_cutoff_smooth R m V NV hNV K w t r C ht hr hW hK.
have [A hA] := (norm_class_firstP hN hNV setT cut).1 (hCut 1%N).
have [E hE] := (norm_class_firstP hN hScalar setT w).1 (scaled_cutoff_smooth hW 1%N).
have hAAt x : has_norm_differential N NV setT cut x (A x) := norm_class_one_differential hA Logic.I.
have hEAt x : has_norm_differential N (fun z:R^o=>`|z|) setT w x (E x) :=
  norm_class_one_differential hE Logic.I.
have hProd x (hx:punctured x) : A x=scalar_vector_product_linear_term (1-w x) (K x) (- E x) (D x).
  have hRestr := @norm_differential_restrict R X V N NV setT punctured cut x (A x)
    (fun _ _=>Logic.I) (@essential_kernel_punctured_interior R X N hN x hx) (hAAt x).
  have hC1 := @norm_differential_constant R X R^o N (fun z:R^o=>`|z|) hN hScalar setT x 1
    (norm_full_domain_interior N x).
  have hSub := norm_differential_subtract hN hScalar hC1 (hEAt x).
  rewrite sub0r in hSub.
  have hSubR := @norm_differential_restrict R X R^o N (fun z:R^o=>`|z|)
    setT punctured (fun z=>1-w z) x (-E x) (fun _ _=>Logic.I)
    (@essential_kernel_punctured_interior R X N hN x hx) hSub.
  have hP := @norm_differential_scalar_product R X V N NV hN hNV punctured
    (fun z=>1-w z) K x (-E x) (D x) hSubR (hD x hx).
  exact (@norm_differential_unique R X V N NV hN hNV punctured cut x (A x) _ hRestr hP).
have hA0 : A 0=0.
  have hConst := @norm_differential_constant R X V N NV hN hNV setT 0 0 (norm_full_domain_interior N 0).
  have hCzero h : N h<t*r -> (0:V)=cut (0+h).
    move=>hh.
    have hx : N (0+h-0)<=t*r by rewrite add0r subr0; exact: ltW hh.
    by rewrite (scaled_cutoff_inner hW hx) subrr scale0r.
  have hLocal := @norm_differential_local_agreement R X V N NV hN
    setT setT (fun _=>0) cut 0 0 (t*r) hTR (fun _ _=>iff_refl True)
    (fun h hh _=>hCzero h hh) hConst.
  exact (@norm_differential_unique R X V N NV hN hNV setT cut 0 (A 0) 0 (hAAt 0) hLocal).
exists A; split; first exact hAAt.
split.
- move=>x hx.
  have hPos : 0<N x := lt_trans hr hx.
  have hNe : punctured x by rewrite -(@real_norm_positive R X N hN.1 hN.2).
  have hGap : 0<N x-r by rewrite subr_gt0.
  have hNear h : N h<N x-r -> r<N (x+h).
    move=>hh.
    have hTri := real_seminorm_triangle hN.1 (x+h) (-h).
    rewrite addrK (real_seminorm_negate hN.1) in hTri.
    lra.
  have hConst := @norm_differential_constant R X R^o N (fun z:R^o=>`|z|) hN hScalar setT x 0
    (norm_full_domain_interior N x).
  have hSame h (hh:N h<N x-r) (_:True) : (0:R^o)=w (x+h).
    have hOut : r<=N (x+h-0).
      rewrite subr0; exact (ltW (@hNear h hh)).
    exact: esym (scaled_cutoff_outer hW hOut).
  have hLocal := @norm_differential_local_agreement R X R^o N (fun z:R^o=>`|z|) hN
    setT setT (fun _=>0) w x 0 (N x-r) hGap (fun _ _=>iff_refl True) hSame hConst.
  have hEzero : E x=0 :=
    @norm_differential_unique R X R^o N (fun z:R^o=>`|z|) hN hScalar
      setT w x (E x) 0 (hEAt x) hLocal.
  have hOut : r<=N (x-0) by rewrite subr0; exact: ltW hx.
  rewrite (@hProd x hNe) hEzero (scaled_cutoff_outer hW hOut) /scalar_vector_product_linear_term
    oppr0 subr0 scale1r.
  by apply: hom_ext=>v; rewrite hom_addE hom_compE hom_zeroE linear0 add0r.
- move=>x v.
  have hCV : 0<=(C/r)*N v := mulr_ge0 (divr_ge0 hC (ltW hr)) (real_seminorm_nonnegative hN.1 v).
  case:(eqVneq x 0)=>[->|hx].
  + rewrite hA0 sub0r.
    change (is_true (NV (-(D 0 v))<=NV (D 0 v)+((C/r)*N v)*NV (K 0))).
    rewrite (real_seminorm_negate hNV.1) lerDl.
    exact (mulr_ge0 hCV (real_seminorm_nonnegative hNV.1 (K 0))).
  + have hErr : (A x-D x) v=-(w x*:D x v+(E x v)*:K x).
      rewrite (@hProd x hx) /scalar_vector_product_linear_term.
      rewrite (linB (@hom_eval_linear R X V v)) hom_addE hom_compE hom_scaleE.
      change ((- E x v)*:K x+(1-w x)*:D x v-D x v=-(w x*:D x v+(E x v)*:K x)).
      have hs : (1-w x)*:D x v-D x v= -(w x*:D x v).
        by rewrite scalerBl scale1r addrAC subrr add0r.
      by rewrite -addrA hs scaleNr opprD addrC.
    rewrite hErr (real_seminorm_negate hNV.1).
    apply: le_trans (real_seminorm_triangle hNV.1 _ _) _.
    rewrite !(real_seminorm_scale hNV.1).
    have /andP [hW0 hW1] := scaled_cutoff_range hW x.
    rewrite (ger0_norm hW0).
    apply: lerD.
    * rewrite -[X in _<=X]mul1r.
      exact (ler_wpM2r (real_seminorm_nonnegative hNV.1 (D x v)) hW1).
    * have hEbound : `|E x v|<=(C/r)*N v := scaled_cutoff_differential_bound hW (hEAt x) v.
      exact (ler_wpM2r (real_seminorm_nonnegative hNV.1 (K x)) hEbound).
Qed.
End KernelCutoffDifferential.
