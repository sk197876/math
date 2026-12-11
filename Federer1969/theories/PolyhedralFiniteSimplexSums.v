(** Federer (1969), 4.1.32, p. 393: begin the
    final cell refinement with finitely many actual simplex
    generators. In positive degree a negative generator is
    the same simplex with its first two vertices exchanged.
    Use the original least subgroup and least real span;
    no finite-word construction replaces either opaque class.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  fingroup perm classical_sets reals lra.
From Federer Require Import Hom ModuleQuotient RealNormUP NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet ConvexHull CurrentSpaces
  CurrentSimplexFirstSwap OrientedSimplexCurrentSealed OrientedSimplexFirstSwap
  PolyhedralCurrentGenerators PolyhedralCurrentAlgebra PolyhedralFullSimplex
  TopologicalGroupUP GeneratedAdditiveSubgroupUP GeneratedLinearSubspaceUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [polyhedral_simplex_first_swap_hull]: reversing
    the first pair changes orientation but preserves the
    literal full vertex hull, supporting the final refinement
    of Federer 4.1.32, p. 393, by the transposition law
    of 4.1.11, p. 366. *)
Lemma polyhedral_simplex_first_swap_hull (R:realType) n j
    (v:'I_(j.+2)->R_n R n):
  @polyhedral_simplex_vertex_hull R n j.+1
    (current_simplex_first_swap v)=
  @polyhedral_simplex_vertex_hull R n j.+1 v.
Proof.
rewrite /polyhedral_simplex_vertex_hull;congr convex_hull.
apply/seteqP;split=>x [i <-].
- exists (tperm ord0 (lift ord0 ord0) i);by [].
- exists (tperm ord0 (lift ord0 ord0) i).
  by rewrite /current_simplex_first_swap tpermK.
Qed.

Section PolyhedralFiniteSimplexSums.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation X:=(R_n R n).
Local Notation m:=j.+1.
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X
  (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation C:=(@current_space R h2 n Full hFull m).
Local Notation Vertices:=('I_(m.+1)->X).
Local Notation F:=(fun v:Vertices=>@OrientedSimplexCurrent.value R h2 n m v).
Local Notation hull:=(fun v:Vertices=>@polyhedral_simplex_vertex_hull R n m v).
Variable K:smooth_compact_set
  (inner_norm_real_norm (@euclidean_inner_productP R n)) Full.
Local Notation hull_in_K:=(fun v:Vertices=>hull v `<=` smooth_compact_carrier K).

(** Source for [integral_polyhedral_finite_positive_simplex_sum]:
    every positive-degree original integral chain is a finite
    sum of ordered simplex generators in its original K,
    supporting the last proposition of 4.1.32, p. 393.
    Repeated generators are allowed here, before common-cell
    refinement. The zero chain has an empty sum. *)
Theorem integral_polyhedral_finite_positive_simplex_sum (T:C):
  @integral_polyhedral_current_class R h2 n m Full hFull K T->
  exists s:seq Vertices,(forall v,v\in s->hull_in_K v) /\
    T=\sum_(v<-s) F v.
Proof.
pose Good:=fun T:C=>exists s:seq Vertices,
  (forall v,v\in s->hull_in_K v) /\T=\sum_(v<-s) F v.
have hGood:is_subgroup (fun S T:C=>S+T) (fun T:C=>-T) 0 Good.
  constructor.
  - exists [::];split;first by move=>v;rewrite in_nil.
    by rewrite big_nil.
  - move=>S U0 [s [hS ->]] [t [hT ->]].
    exists (s++t);split.
    + move=>v;rewrite mem_cat=>/orP [hv|hv].
      * exact:hS v hv.
      * exact:hT v hv.
    + by rewrite big_cat.
  - move=>S [s [hS ->]].
    exists [seq current_simplex_first_swap v|v<-s];split.
    + move=>v /mapP [w hw ->].
      by rewrite polyhedral_simplex_first_swap_hull;exact:hS w hw.
    + rewrite big_map /= -sumrN.
      apply:eq_bigr=>v _;exact:esym (@oriented_simplex_current_first_swap R h2 j n v).
apply:(generated_additive_subgroup_least
  (@integral_polyhedral_current_class_laws R h2 n m Full hFull K) hGood).
move=>S [v [hHull hValue]].
rewrite polyhedral_full_simplex in hValue.
exists [::v];split.
- move=>w;rewrite in_cons in_nil orbF=>/eqP ->;exact:hHull.
- by rewrite big_cons big_nil addr0 hValue.
Qed.

(** Source for [real_polyhedral_finite_positive_simplex_sum]:
    every positive-degree original real polyhedral chain is a
    finite sum with positive real coefficients and original
    simplex hulls in K, supporting 4.1.32, p. 393.
    Negative scaling is absorbed by reversing the first two
    vertices; zero scaling uses the empty family. These finite
    witnesses precede, and do not assume, cell refinement. *)
Theorem real_polyhedral_finite_positive_simplex_sum (T:C):
  @polyhedral_current_subspace R h2 n m Full hFull K T->
  exists s:seq (R*Vertices),
    (forall p,p\in s->0<p.1 /\hull_in_K p.2) /\
    T=\sum_(p<-s) p.1*:F p.2.
Proof.
pose Good:=fun T:C=>exists s:seq (R*Vertices),
  (forall p,p\in s->0<p.1 /\hull_in_K p.2) /\
  T=\sum_(p<-s) p.1*:F p.2.
have hZero:Good 0.
  exists [::];split;first by move=>p;rewrite in_nil.
  by rewrite big_nil.
have hAdd:forall S T:C,Good S->Good T->Good (S+T).
  move=>S U0 [s [hS ->]] [t [hT ->]].
  exists (s++t);split.
  - move=>p;rewrite mem_cat=>/orP [hp|hp].
    + exact:hS p hp.
    + exact:hT p hp.
  - by rewrite big_cat.
have hScale:forall (c:R) (T:C),Good T->Good (c*:T).
  move=>c S [s [hS ->]].
  case:(ltgtP 0 c)=>[hc|hc|hc].
  - exists [seq (c * p.1, p.2) | p <- s]; split.
    + move=>p /mapP [q hq ->];have [hq0 hHull]:=hS q hq.
      split;last exact:hHull.
      exact:mulr_gt0 hc hq0.
    + rewrite big_map /= scaler_sumr.
      apply: eq_bigr=> p _; by rewrite scalerA.
  - exists [seq (-c * p.1, current_simplex_first_swap p.2) | p <- s]; split.
    + move=>p /mapP [q hq ->];have [hq0 hHull]:=hS q hq.
      split;last by rewrite polyhedral_simplex_first_swap_hull.
      apply:mulr_gt0;last exact:hq0.
      by rewrite oppr_gt0.
    + rewrite big_map /= scaler_sumr.
      apply:eq_bigr=>p _.
      by rewrite oriented_simplex_current_first_swap scalerN mulNr scaleNr opprK scalerA.
  - by rewrite -hc scale0r;exact:hZero.
pose W:=@Subspace R C Good hZero hAdd hScale.
have hIntegral:@integral_polyhedral_current_class R h2 n m Full hFull K `<=` W.
  move=>S hS.
  have [s [hHull ->]]:=integral_polyhedral_finite_positive_simplex_sum hS.
  exists [seq (1:R,v)|v<-s];split.
  - move=>p /mapP [v hv ->];split;first exact:ltr01.
    exact:hHull v hv.
  - rewrite big_map /=;apply:eq_bigr=>v _;by rewrite scale1r.
exact:(@generated_linear_subspace_least R C
  (@integral_polyhedral_current_class R h2 n m Full hFull K)
  (@polyhedral_current_subspace R h2 n m Full hFull K)
  (@polyhedral_current_subspace_laws R h2 n m Full hFull K) W hIntegral T).
Qed.
End PolyhedralFiniteSimplexSums.
