(** Federer (1969), 4.1.32, p. 393: retain
    the finitely many distinct containing planes of
    the original simplex expression. Remove only
    dependent simplexes, whose actual currents are
    zero, and duplicate plane witnesses. No
    plane of an impossible dimension is selected.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AffineSubspaceSpace SmoothCompactSet CurrentSpaces
  CurrentSupportGeometry CurrentSimplexFrame OrientedSimplexCurrentSealed
  OrientedSimplexCurrentLaws OrientedSimplexDependentZero OrientedSimplexHullSupport
  PolyhedralCurrentGenerators PolyhedralCurrentAlgebra PolyhedralFiniteSimplexSums
  NondegenerateSimplexPlane CurrentFiniteSupportUnion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralFinitePlaneCover.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation m:=j.+1.
Local Notation X:=(R_n R n).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X
  (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation C:=(@current_space R h2 n Full hFull m).
Local Notation Vertices:=('I_(m.+1)->X).
Local Notation F:=(fun v:Vertices=>@OrientedSimplexCurrent.value R h2 n m v).
Variable K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) Full.

(** Source for [real_polyhedral_finite_plane_cover]:
    every original real polyhedral m-current has
    a finite family of distinct containing
    affine m-planes covering its actual support,
    supporting the final proposition of 4.1.32,
    p. 393. The zero current has
    an empty permissible cover; no nonempty
    simplex or point is assumed. *)
Theorem real_polyhedral_finite_plane_cover (T:C):
  @polyhedral_current_subspace R h2 n m Full hFull K T->
  exists q (A:'I_q->set X),
    (forall i,@is_affine_subspace_dim R X m (A i)) /\injective A /\
    @current_support R h2 n Full hFull m T `<=` [set x|exists i,A i x].
Proof.
move=>hPoly.
have[s [hMember hValue]]:=@real_polyhedral_finite_positive_simplex_sum R h2 n j K T hPoly.
pose good:=fun p:R*Vertices=>asbool (is_nondegenerate_current_simplex p.2).
pose chosen:=[seq p<-s|good p].
have hFilter:forall u:seq (R*Vertices),
    \sum_(p<-u) p.1*:F p.2=\sum_(p<-[seq p<-u|good p]) p.1*:F p.2.
  elim=>[|p u ih];first by rewrite !big_nil.
  rewrite big_cons /= /good;case:(asboolP (is_nondegenerate_current_simplex p.2))=>hV.
  - by rewrite big_cons ih.
  - by rewrite (@oriented_simplex_current_dependent_zero R h2 n m p.2 hV)
      scaler0 add0r ih.
pose N:=size chosen.
pose p (i:'I_N):R*Vertices:=nth (0,(fun _=>0)) chosen i.
have hGenuine i:is_nondegenerate_current_simplex (p i).2.
  have hIn:p i\in chosen:=mem_nth (0,(fun _=>0)) (ltn_ord i).
  move:hIn;rewrite /chosen mem_filter=>/andP [/asboolP hV _];exact:hV.
have hExists:forall i:'I_N,exists A:set X,@is_affine_subspace_dim R X m A /\
    @polyhedral_simplex_vertex_hull R n m (p i).2 `<=` A.
  move=>i;exact:(@nondegenerate_simplex_plane_exists R n m (p i).2 (hGenuine i)).
have[P hP]:=choice hExists.
pose planes:=undup [seq P i|i<-enum 'I_N].
pose q:=size planes.
pose A (k:'I_q):set X:=nth set0 planes k.
have hPlane k:@is_affine_subspace_dim R X m (A k).
  have hIn:A k\in planes:=mem_nth set0 (ltn_ord k).
  rewrite /planes mem_undup in hIn.
  have[i _ hi]:=mapP hIn;rewrite hi;exact:(hP i).1.
have hInjective:injective A.
  move=>i k hEqual;apply:val_inj.
  apply/eqP;rewrite -(@nth_uniq [the eqType of set X] set0 planes i k
    (ltn_ord i) (ltn_ord k) (undup_uniq _)).
  apply/eqP; exact hEqual.
have hPresent i:exists k:'I_q,A k= P i.
  have hIn:P i\in planes.
    rewrite /planes mem_undup;apply/mapP;exists i;first by rewrite mem_enum.
    reflexivity.
  have hIndex:(index (P i) planes<size planes)%N by rewrite index_mem.
  exists (Ordinal hIndex).
  change (nth (set0:set X) planes (index (P i) planes) = P i).
  exact:(@nth_index [the eqType of set X] (set0:set X) (P i) planes hIn).
have hFiniteValue:T=\sum_(i<N) (p i).1*:F (p i).2.
  rewrite hValue (hFilter s) (big_nth ((0:R),((fun _=>0):Vertices))) big_mkord.
  reflexivity.
exists q,A;split;first exact:hPlane.
split;first exact:hInjective.
rewrite hFiniteValue.
apply:(@current_finite_weighted_support_subset R h2 n m Full hFull
  [set x|exists k:'I_q,A k x] N (fun i=>(p i).1) (fun i=>F (p i).2)).
move=>i x hx;have[k hk]:=hPresent i;exists k;rewrite hk.
apply:(hP i).2.
exact:(@oriented_simplex_current_hull_support R h2 n m (p i).2 x hx).
Qed.
End PolyhedralFinitePlaneCover.
