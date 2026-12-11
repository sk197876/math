(** Federer (1969), 4.1.32, p. 393: write
    the original top-degree chain as finitely many
    unit-oriented coordinate regions before common cuts.
    Reuse the already proved positive simplex
    expressions; discard dependent zero simplexes and
    apply the exact genuine-simplex orientation law.
    These finite witnesses do not redefine the
    original opaque polyhedral classes.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ConvexHull SmoothCompactSet CurrentSpaces CurrentSimplexFrame
  OrientedSimplexCurrentSealed OrientedSimplexDependentZero
  EuclideanLebesgueDimensions EuclideanCharacteristicRestriction
  EuclideanRestrictedCompactSupport PolyhedralCurrentGenerators PolyhedralCurrentAlgebra
  PolyhedralConvexCellDefinitions PolyhedralFiniteSimplexSums
  FullSimplexEuclideanOrientation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TopPolyhedralRegionExpressions.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable j:nat.
Local Notation n:=j.+1.
Local Notation X:=(R_n R n).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X
  (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation C:=(@current_space R h2 n Full hFull n).
Local Notation V:=('I_(n.+1)->X).
Local Notation F:=(fun v:V=>@OrientedSimplexCurrent.value R h2 n n v).
Variable K:smooth_compact_set
  (inner_norm_real_norm (@euclidean_inner_productP R n)) Full.

(** Source for [is_top_polyhedral_signed_unit]: one
    literal nonempty compact coordinate region with
    coefficient one or minus one inside the original
    compact index, supporting common cell multiplicities
    in 4.1.32, p. 393. This is a
    supporting witness predicate; it does not replace
    the original affine-image definition of a cell. *)
Definition is_top_polyhedral_signed_unit (S:C):Prop:=
  exists (W:set X) (hRegion:@is_compact_polyhedral_region R n W) (e:R),
    (exists x,W x) /\W `<=` smooth_compact_carrier K /\
    (e= 1 \/e= -1) /\S=e*:(@euclidean_fundamental_restricted_current R h2 n W
      (@compact_euclidean_region_measurable R n W hRegion.1)).

(** Source for [genuine_top_simplex_signed_unit]: every
    genuine original top-degree simplex with hull in
    K has the exact signed-unit region description,
    supporting 4.1.32, p. 393. The actual
    hull and coefficient normalization are conclusions
    of the preceding prism and affine integral laws. *)
Lemma genuine_top_simplex_signed_unit (v:V):
  is_nondegenerate_current_simplex v->
  @polyhedral_simplex_vertex_hull R n n v `<=` smooth_compact_carrier K->
  is_top_polyhedral_signed_unit (F v).
Proof.
move=>hV hHull.
have[hRegion [e [hSign hValue]]]:=@full_simplex_euclidean_orientation R h2 n v hV.
exists (@polyhedral_simplex_vertex_hull R n n v),hRegion,e.
split.
- exists (v ord0);apply:convex_hull_includes;by exists ord0.
- split;first exact:hHull.
  by split.
Qed.

(** Source for [integral_top_polyhedral_unit_expression]:
    the original top-degree integral chain is a
    finite sum of signed unit region currents, with
    every region in its original compact index K,
    supporting the final proposition of 4.1.32,
    p. 393. Dependent generators are removed
    because their actual currents vanish; the zero
    chain retains an empty finite expression. *)
Theorem integral_top_polyhedral_unit_expression (T:C):
  @integral_polyhedral_current_class R h2 n n Full hFull K T->
  exists s:seq C,(forall S,S\in s->is_top_polyhedral_signed_unit S) /\
    T=\sum_(S<-s) S.
Proof.
move=>hT.
have[s [hHull hValue]]:=@integral_polyhedral_finite_positive_simplex_sum R h2 n j K T hT.
pose good:=fun v:V=>asbool (is_nondegenerate_current_simplex v).
pose chosen:=[seq v<-s|good v].
have hFilter:forall u:seq V,\sum_(v<-u) F v=\sum_(v<-[seq v<-u|good v]) F v.
  elim=>[|v u ih];first by rewrite !big_nil.
  rewrite big_cons /= /good.
  case:(asboolP (is_nondegenerate_current_simplex v))=>hV.
  - by rewrite big_cons ih.
  - by rewrite (@oriented_simplex_current_dependent_zero R h2 n n v hV) add0r ih.
exists [seq F v|v<-chosen];split.
- move=>S /mapP [v hv ->].
  move:hv;rewrite /chosen mem_filter=>/andP [/asboolP hV hv].
  exact:genuine_top_simplex_signed_unit hV (hHull v hv).
- rewrite big_map /=;exact:eq_trans hValue (hFilter s).
Qed.

(** Source for [real_top_polyhedral_unit_expression]:
    the same original top-degree real polyhedral
    chain has finitely many positive real weights
    on signed unit region currents in K, as
    required by the final paragraph of 4.1.32,
    p. 393. No topology closure or integral
    coefficient restriction is imposed on the real
    version. Empty expressions and degenerate input
    simplexes are retained. *)
Theorem real_top_polyhedral_unit_expression (T:C):
  @polyhedral_current_subspace R h2 n n Full hFull K T->
  exists s:seq (R*C),
    (forall p,p\in s->0<p.1 /\is_top_polyhedral_signed_unit p.2) /\
    T=\sum_(p<-s) p.1*:p.2.
Proof.
move=>hT.
have[s [hMembers hValue]]:=@real_polyhedral_finite_positive_simplex_sum R h2 n j K T hT.
pose good:=fun p:R*V=>asbool (is_nondegenerate_current_simplex p.2).
pose chosen:=[seq p<-s|good p].
have hFilter:forall u:seq (R*V),\sum_(p<-u) p.1*:F p.2=
    \sum_(p<-[seq p<-u|good p]) p.1*:F p.2.
  elim=>[|p u ih];first by rewrite !big_nil.
  rewrite big_cons /= /good.
  case:(asboolP (is_nondegenerate_current_simplex p.2))=>hV.
  - by rewrite big_cons ih.
  - by rewrite (@oriented_simplex_current_dependent_zero R h2 n n p.2 hV) scaler0 add0r ih.
exists [seq (p.1,F p.2)|p<-chosen];split.
- move=>p /mapP [u hu ->].
  move:hu;rewrite /chosen mem_filter=>/andP [/asboolP hV hu].
  have[hPositive hHull]:=hMembers u hu.
  split;first exact:hPositive.
  exact:genuine_top_simplex_signed_unit hV hHull.
- rewrite big_map /=;exact:eq_trans hValue (hFilter s).
Qed.
End TopPolyhedralRegionExpressions.
