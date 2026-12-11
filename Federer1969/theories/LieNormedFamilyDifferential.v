(** Federer (1969), 4.1.34, p. 394: collect the
    finitely many original vector fields before applying
    the multilinear differential formula of 3.1.1(4),
    p. 210. Only the existing abstract product laws
    are used.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals lra.
From Federer Require Import Hom Bilinear RealNormUP NormDifferentialUP
  NormedFamilyUP NormedFamilyLaws NormedFamilyLinearAssembly
  FiniteCommonRadius.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [lie_normed_family_differential]: finite
    coordinate assembly in the product of 3.1.1(4),
    p. 210, used for the variable vector fields
    in Federer 4.1.34, p. 394. Existence is proved
    from the independent product specification. An explicit
    interior condition retains the empty product. *)
Theorem lie_normed_family_differential (R:realType) k
    (X:lmodType R) (V:'I_k->lmodType R) (P:lmodType R)
    (NX:X->R) (N:forall i,V i->R) (PN:P->R)
    (hNX:is_real_norm NX) (hN:forall i,is_real_norm (N i))
    (coordinate:forall i,Hom P (V i))
    (hP:is_normed_family N coordinate PN)
    (U:X->Prop) (f:forall i,X->V i) x
    (A:forall i,Hom X (V i)):
  norm_domain_interior NX U x ->
  (forall i,has_norm_differential NX (N i) U (f i) x (A i)) ->
  exists F:X->P,exists D:Hom X P,
    (forall y i,coordinate i (F y)=f i y) /\
    (forall v i,coordinate i (D v)=A i v) /\
    has_norm_differential NX PN U F x D.
Proof.
move=>hInterior hA.
have hSurjective y:exists u:P,forall i,coordinate i u=f i y.
  have [u hu]:=normed_family_surjective hP [ffun i=>f i y].
  exists u=>i;by rewrite hu ffunE.
have [F hF]:=choice hSurjective.
have [D [hD hBound]]:=@normed_family_linear_assembly R k X V P NX N
  coordinate PN hP A (fun i=>norm_differential_bounded (hA i)).
exists F,D;split=>//;split=>//;constructor=>// epsilon hEpsilon.
pose eta:=epsilon/(k.+1)%:R.
have hDenominator:0<((k.+1)%:R:R) by rewrite ltr0n.
have hEta:0<eta by rewrite /eta divr_gt0.
have hEach (i:'I_k):exists d:R,0<d /\forall v,NX v<d ->
    (U (x+v)->N i (f i (x+v)-f i x-A i v)<=eta*NX v).
  have [d [hd hRemainder]]:=norm_differential_remainder (hA i) hEta.
  exists d;split=>// v hv hDomain;exact (@hRemainder v hDomain hv).
have [delta [hDelta hAll]]:=@finite_common_radius R
  (Finite.clone 'I_k _) X NX
  (fun i v=>U (x+v)->N i (f i (x+v)-f i x-A i v)<=eta*NX v) hEach.
exists delta;split=>// v hDomain hSmall.
rewrite (normed_family_norm hP).
have hSum:(\sum_(i<k) N i (coordinate i (F (x+v)-F x-D v)))
    <=k%:R*(eta*NX v).
  have hConstant:(\sum_(i<k) eta*NX v)=k%:R*(eta*NX v).
    by rewrite sumr_const card_ord mulr_natl.
  rewrite -hConstant.
  apply:ler_sum=>i _;rewrite !(linB (hom_linear (coordinate i))) !hF hD.
  exact (@hAll i v hSmall hDomain).
apply:le_trans hSum _.
have hCount:(k%:R:R)<=(k.+1)%:R by rewrite ler_nat leqnSn.
have hRatio:(k%:R:R)/(k.+1)%:R<=1 by rewrite ler_pdivrMr // mul1r.
have hCoefficient:k%:R*eta<=epsilon.
  rewrite /eta mulrCA.
  have h:=ler_wpM2l (ltW hEpsilon) hRatio.
  by rewrite mulr1 in h.
rewrite mulrA;apply:ler_wpM2r=>//.
exact:real_seminorm_nonnegative hNX.1 v.
Qed.
