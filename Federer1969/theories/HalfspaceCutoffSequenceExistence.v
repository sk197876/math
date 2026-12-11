(** Federer (1969), 4.1.32, p. 393: prove
    existence of the independent closed-side smooth
    approximation by applying the preceding opaque
    scalar unit cutoff to (k+1)(a(x)-c).
    This formula is an existence witness only.
    Consumers use the sealed laws.  *)
From mathcomp Require Import all_boot all_order all_algebra reals lra.
From Federer Require Import Hom LinearBasis FiniteCoordinates RealNormUP
  NormDifferentialUP NormOpenDomainLaws NormFiniteLinearBound NormRegularity
  NormRegularityOperations ContinuousMultilinearSealed InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth HalfspaceCutoffSequenceUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [halfspace_cutoff_sequence_exists]: a
    genuine smooth sequence with all original closed-side
    values exists, supporting 4.1.32, p. 393,
    by the scalar cutoff of 3.1.11, p. 223.
    The zero covector and empty halfspace cases
    require no special choices. *)
Theorem halfspace_cutoff_sequence_exists (R:realType) n
    (a:Hom (R_n R n) R^o) (c:R):
  exists g:nat->R_n R n->R,is_halfspace_cutoff_sequence a c g.
Proof.
pose X:=R_n R n.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose NR:=fun t:R^o=>`|t|.
pose hNR:=@scalar_absolute_value_norm R.
pose cutoff:=@ScalarUnitCutoff.value R.
have hCutoff:=@ScalarUnitCutoff.laws R.
have hCutoffSmooth:norm_class_all_orders hNR hNR (fun _=>True) cutoff.
  exact:(@scalar_unit_cutoff_class_infinity R
    (fun j=>@ContinuousMultilinear.space R j R^o R^o NR NR hNR hNR)
    (fun j=>@ContinuousMultilinear.evaluation R j R^o R^o NR NR hNR hNR)
    (fun j=>@ContinuousMultilinear.norm R j R^o R^o NR NR hNR hNR)
    (fun j=>@ContinuousMultilinear.laws R j R^o R^o NR NR hNR hNR)).
pose g:=fun (k:nat) (x:X)=>cutoff (k.+1%:R*(a x-c)).
exists g;constructor.
- move=>k j.
  have hA:=@norm_class_linear R X R^o NX NR hNX hNR (fun _=>True) a j
    (fun x hx=>@norm_full_domain_interior R X NX x)
    (@norm_finite_linear_bounded R X R^o NX NR hNX hNR n
      (@coordinate_basis R n) (@coordinate_basisP R n) a).
  have hC:=@norm_class_constant R X R^o NX NR hNX hNR (fun _=>True) c j
    (fun x hx=>@norm_full_domain_interior R X NX x).
  have hInput:=norm_class_scale k.+1%:R (norm_class_subtract hA hC).
  exact:(@norm_class_compose_on R X R^o R^o NX NR NR hNX hNR hNR
    (fun _=>True) (fun _=>True) (fun x=>k.+1%:R*(a x-c)) cutoff j
    (fun x hx=>I) hInput (hCutoffSmooth j)).
- move=>k x;exact:scalar_unit_cutoff_bounds hCutoff _.
- move=>k x hx.
  apply (@scalar_unit_cutoff_lower R cutoff hCutoff (k.+1%:R*(a x-c))).
  have hNonnegative:(0:R)<=k.+1%:R:=ler0n _ _.
  have hSide : a x-c<=0 by rewrite subr_le0.
  have hScaled := ler_wpM2l hNonnegative hSide.
  by rewrite mulr0 in hScaled.
- move=>x hx.
  pose r:=a x-c.
  have hr:0<r by rewrite /r subr_gt0.
  pose N:=Num.bound r^-1.
  have hInverseNonnegative:0<=r^-1 by rewrite invr_ge0;exact:ltW hr.
  have hArch:r^-1<N%:R:=archi_boundP hInverseNonnegative.
  exists N=>k hk.
  apply (@scalar_unit_cutoff_upper R cutoff hCutoff (k.+1%:R*r)).
  rewrite -ler_pdivrMr // div1r.
  apply:le_trans (ltW hArch) _.
  by rewrite ler_nat;exact:leq_trans hk (leqnSn k).
Qed.
