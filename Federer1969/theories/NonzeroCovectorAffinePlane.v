(** Federer (1969), 4.1.32, p. 393: each
    effective affine cutting equation in common
    m-dimensional coordinates is an (m-1)-plane.
    Reuse the actual epimorphism kernel-frame theorem
    of 3.2.9, p. 247, and the finite-span
    Grassmann laws of 1.6.1–1.6.2, pp. 23–24.
    The kernel frame and a level point are only
    local existence witnesses.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Hom FiniteCoordinates GrassmannAbbreviations
  EuclideanInnerProduct EuclideanOneCoordinate SubspaceCarrier FiniteSpans
  FiniteSpanSpace GrassmannSubspaces AffineSubspaceSpace
  EuclideanKernelFrameUP EuclideanKernelFrameExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nonzero_covector_nonzero_value]: an
    effective original covector takes a nonzero value,
    by extensionality of the linear map, supporting
    affine cut planes in 4.1.32, p. 393.
    No basis or dimension hypothesis is required. *)
Lemma nonzero_covector_nonzero_value (R:fieldType) (X:lmodType R)
    (a:Hom X R^o):a!=0->exists x,a x!=0.
Proof.
move=>ha;case:(pselect (exists x,a x!=0))=>[hThere|hNone];first exact:hThere.
exfalso;have hZero:a=0.
  apply:hom_ext=>x.
  case:(eqVneq (a x) 0)=>[hValue|hNonzero];first exact:hValue.
  exfalso;apply:hNone;by exists x.
by rewrite hZero eqxx in ha.
Qed.

(** Source for [nonzero_covector_affine_plane]: the
    literal level set of a nonzero covector in
    R^(1+j) is an affine j-plane, supplying the
    original pairwise cut-plane condition of 4.1.32,
    p. 393. The cut value is arbitrary and
    the dimension-j kernel is proved from the preceding
    epimorphism theorem, rather than imposed. *)
Theorem nonzero_covector_affine_plane (R:realType) j
    (a:Hom (R_n R (1+j)%N) R^o) (c:R):
  a!=0->@is_affine_subspace_dim R (R_n R (1+j)%N) j
    [set x:R_n R (1+j)%N|a x=c].
Proof.
move=>ha;have[v hv]:=nonzero_covector_nonzero_value ha.
pose X:=R_n R (1+j)%N.
pose Y:=R_n R 1%N.
have hLinear:linear (fun x:X=>@euclidean_one_embed R (a x)).
  move=>r x y;apply/ffunP=>i.
  rewrite /euclidean_one_embed !ffunE.
  exact:linearP a r x y.
pose L:=@HomMap R X Y (fun x=>@euclidean_one_embed R (a x))
  (introT (asboolP _) hLinear).
have hEval (x:X) (i:'I_1) : (L x) i = a x.
  change ((euclidean_one_embed (a x)) i = a x).
  by rewrite /euclidean_one_embed ffunE.
have hSurjective:forall y:Y,exists x,L x=y.
  move=>y;exists ((y ord0/a v)*:v);apply/ffunP=>i.
  rewrite hEval linearZ; change ((y ord0 / a v) * a v = y i).
  by rewrite mulfVK // (ord1 i).
have[e [hIndependent hKernel]]:=@euclidean_epimorphism_kernel_frame_exists R 1%N j L hSurjective.
pose V:=@finite_span_subspace R X j e.
pose G:@G R X j:=@GrassmannSubspace R X j V
  (ex_intro _ (@finite_span_basis R X j e) (@finite_span_basisP R X j e hIndependent)).
pose u:=(c/a v)*:v.
have hPoint:a u=c.
  rewrite /u linearZ; change ((c / a v) * a v = c).
  by rewrite mulfVK.
have hLZero x:L x=0<->a x=0.
  split.
  - move=>h;have h0:=congr1 (fun y:Y=>y ord0) h.
    change ((L x) ord0 = (0:Y) ord0) in h0.
    by rewrite hEval ffunE in h0.
  - move=>h;apply/ffunP=>i.
    by rewrite hEval h ffunE.
have hSubtract (x:X) : a (x-u) = a x-c.
  transitivity (a x - a u); first exact: (linearB a x u).
  by rewrite hPoint.
exists u,G;apply/seteqP;split=>x hx.
- rewrite /affine_coset /G /V.
  apply:(hKernel (x-u)).1;apply:(hLZero (x-u)).2.
  change (a x = c) in hx.
  by rewrite (hSubtract x) hx subrr.
- have hZero:L (x-u)=0:=(hKernel (x-u)).2 hx.
  have hValue: a x-c=0.
    have h := (hLZero (x-u)).1 hZero.
    by rewrite -hSubtract.
  change (a x = c).
  apply/eqP; by rewrite -subr_eq0 hValue.
Qed.

(** Source for [nonzero_covector_successor_affine_plane]:
    the same original cut-plane law at the successor
    dimension notation used by the current statements,
    supporting 4.1.32, p. 393. Only the
    arithmetic identity 1+j=j+1 is changed. *)
Lemma nonzero_covector_successor_affine_plane (R:realType) j
    (a:Hom (R_n R j.+1) R^o) (c:R):
  a!=0->@is_affine_subspace_dim R (R_n R j.+1) j
    [set x:R_n R j.+1|a x=c].
Proof.
have h:=@nonzero_covector_affine_plane R j.
rewrite add1n in h;exact:h a c.
Qed.
