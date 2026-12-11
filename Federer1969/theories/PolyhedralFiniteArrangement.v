(** Federer (1969), 4.1.32, p. 393: refine a
    finite family by its affine face cuts. Closed
    arrangement regions retain every boundary point; two
    distinct signs can meet only in an original cut
    hyperplane. The geometric finite-inequality predicates
    precede any construction or selection of currents.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  finfun classical_sets reals topology lra.
From Federer Require Import Biorthogonal
  Hom RealNormUP NormMetric InnerNorm InnerConvex
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates AffineSubspaceSpace PolyhedralHalfspaceGeometry
  PolyhedralConvexCellDefinitions PolyhedralFiniteHalfspaces.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_polyhedral_region_halfspace]: adding
    one original closed affine cut leaves a compact region
    defined by finitely many linear inequalities, as used
    in the final common refinement of 4.1.32, p. 393.
    Empty regions and zero covectors are included. *)
Lemma compact_polyhedral_region_halfspace (R:realType) m
    (W:set (R_n R m)) (a:Hom (R_n R m) R^o) (c:R):
  @is_compact_polyhedral_region R m W->
  @is_compact_polyhedral_region R m (W `&` polyhedral_closed_halfspace a c).
Proof.
move=>[hCompact [q [b [d hW]]]];split.
- pose XT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)).
  exact (@compact_closedI XT W (@polyhedral_closed_halfspace R m a c)
    hCompact (@polyhedral_halfspace_closed R m a c)).
- exists q.+1,(ordinal_cons a b),(ordinal_cons c d).
  move=>x;split.
  + move=>[hx hCut] i;case:(unliftP ord0 i)=>[k ->|->].
    * rewrite !ordinal_consS;exact:(hW x).1 hx k.
    * by rewrite !ordinal_cons0.
  + move=>hBounds;split.
    * apply:(hW x).2=>i.
      have h:=hBounds (lift ord0 i);by rewrite !ordinal_consS in h.
    * have h:=hBounds ord0;by rewrite !ordinal_cons0 in h.
Qed.

(** Source for [polyhedral_arrangement_region]: an original
    compact region with one chosen closed side of each
    cutting affine hyperplane, supporting 4.1.32, p. 393.
    A sign family is only a finite region index, not
    a canonical geometric or current realisation. *)
Definition polyhedral_arrangement_region (R:realType) m q
    (W:set (R_n R m)) (a:'I_q->Hom (R_n R m) R^o)
    (c:'I_q->R) (sign:{ffun 'I_q->bool}):set (R_n R m):=
  [set x|W x /\forall i,if sign i then a i x<=c i else c i<=a i x].

(** Source for [polyhedral_arrangement_covectors]: the original
    chosen affine sides are written with one common <=
    convention, supporting 4.1.32, p. 393. Reversing a
    side negates both its covector and its bound. *)
Definition polyhedral_arrangement_covectors (R:realType) m q
    (a:'I_q->Hom (R_n R m) R^o) (sign:{ffun 'I_q->bool}) i:
    Hom (R_n R m) R^o:=if sign i then a i else -a i.

(** Source for [polyhedral_arrangement_bounds]: the original
    bound changes sign with its covector, supporting the
    common finite cuts of 4.1.32, p. 393. *)
Definition polyhedral_arrangement_bounds (R:realType) q
    (c:'I_q->R) (sign:{ffun 'I_q->bool}) i:R:=if sign i then c i else -c i.

(** Source for [polyhedral_arrangement_region_halfspaces]: each
    original common region is the base intersected with
    the literal finite chosen halfspaces, supporting 4.1.32,
    p. 393, with no change at boundary points. *)
Lemma polyhedral_arrangement_region_halfspaces (R:realType) m q
    (W:set (R_n R m)) (a:'I_q->Hom (R_n R m) R^o)
    (c:'I_q->R) (sign:{ffun 'I_q->bool}):
  @polyhedral_arrangement_region R m q W a c sign=
    W `&` @polyhedral_finite_halfspaces R m q
      (@polyhedral_arrangement_covectors R m q a sign)
      (@polyhedral_arrangement_bounds R q c sign).
Proof.
apply/seteqP;split.
- move=>x [hx hSides];split;first exact:hx.
  move=>i;have h:=hSides i.
  rewrite /polyhedral_arrangement_covectors /polyhedral_arrangement_bounds.
  case hSign:(sign i);rewrite hSign in h=>//.
  change (is_true (-a i x<= -c i));by rewrite lerN2.
- move=>x [hx hSides];split;first exact:hx.
  move=>i;have h:=hSides i.
  rewrite /polyhedral_arrangement_covectors /polyhedral_arrangement_bounds in h.
  case hSign:(sign i);rewrite hSign in h=>//.
  change (is_true (-a i x<= -c i)) in h;by rewrite lerN2 in h.
Qed.

(** Source for [polyhedral_arrangement_region_closed]: a
    common closed-side region remains closed in the original
    base, supporting the measurable cell cuts of 4.1.32,
    p. 393. The base need not be convex or nonempty. *)
Theorem polyhedral_arrangement_region_closed (R:realType) m q
    (W:set (R_n R m)) (a:'I_q->Hom (R_n R m) R^o)
    (c:'I_q->R) (sign:{ffun 'I_q->bool}):
  @closed (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R m))) W->
  @closed (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R m)))
    (@polyhedral_arrangement_region R m q W a c sign).
Proof.
move=>hW.
rewrite polyhedral_arrangement_region_halfspaces.
pose XT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)).
exact (@closedI XT W _ hW (@polyhedral_finite_halfspaces_closed R m q
  (@polyhedral_arrangement_covectors R m q a sign) (@polyhedral_arrangement_bounds R q c sign))).
Qed.

(** Source for [polyhedral_arrangement_region_polyhedral]:
    every original common region is again a compact
    finite-inequality region, supporting the literal cell
    decomposition in 4.1.32, p. 393. No nonempty
    region or full-dimensional interior is assumed. *)
Theorem polyhedral_arrangement_region_polyhedral (R:realType) m q
    (W:set (R_n R m)) (a:'I_q->Hom (R_n R m) R^o)
    (c:'I_q->R) (sign:{ffun 'I_q->bool}):
  @is_compact_polyhedral_region R m W->
  @is_compact_polyhedral_region R m
    (@polyhedral_arrangement_region R m q W a c sign).
Proof.
elim:q W a c sign=>[|q ih] W a c sign hW.
- have hSet:@polyhedral_arrangement_region R m 0%N W a c sign=W.
    apply/seteqP;split;first by move=>x [hx _].
    move=>x hx;split;first exact hx.
    move=>i; by have := ltn_ord i; rewrite ltn0.
  by rewrite hSet.
- pose b:Hom (R_n R m) R^o:=if sign ord0 then a ord0 else -a ord0.
  pose d:R:=if sign ord0 then c ord0 else -c ord0.
  pose W0:=W `&` polyhedral_closed_halfspace b d.
  pose signs:{ffun 'I_q->bool}:=[ffun i=>sign (lift ord0 i)].
  have hW0:is_compact_polyhedral_region W0.
    exact (@compact_polyhedral_region_halfspace R m W b d hW).
  have hTail:=ih W0 (fun i=>a (lift ord0 i))
    (fun i=>c (lift ord0 i)) signs hW0.
  have hSet:@polyhedral_arrangement_region R m q.+1 W a c sign=
      @polyhedral_arrangement_region R m q W0
        (fun i=>a (lift ord0 i)) (fun i=>c (lift ord0 i)) signs.
    apply/seteqP;split.
    * move=>x [hx hSides];split.
      -- split;first exact:hx.
         have h:=hSides ord0;rewrite /b /d /polyhedral_closed_halfspace.
         case hSign:(sign ord0);rewrite hSign in h=>//.
         change (is_true (-a ord0 x<= -c ord0));by rewrite lerN2.
      -- move=>i;rewrite /signs ffunE;exact:hSides (lift ord0 i).
    * move=>x [[hx hHead] hTailSides];split;first exact:hx.
      move=>i;case:(unliftP ord0 i)=>[k ->|->].
      -- have h:=hTailSides k;by rewrite /signs ffunE in h.
      -- move:hHead;rewrite /b /d /polyhedral_closed_halfspace.
         case hSign:(sign ord0)=>//.
         change (is_true (-a ord0 x<= -c ord0)->
           is_true (c ord0<=a ord0 x)).
         by rewrite lerN2.
  by rewrite hSet.
Qed.

(** Source for [polyhedral_arrangement_cover]: all original
    sign regions cover exactly the base region, used in
    the finite refinement of Federer 4.1.32, p. 393.
    Closed sides retain their shared boundary points. *)
Theorem polyhedral_arrangement_cover (R:realType) m q
    (W:set (R_n R m)) (a:'I_q->Hom (R_n R m) R^o) (c:'I_q->R):
  (\bigcup_sign (@polyhedral_arrangement_region R m q W a c sign))=W.
Proof.
apply/seteqP;split.
- move=>x [sign _ [hx _]];exact:hx.
- move=>x hx.
  exists [ffun i=>a i x<=c i];first exact:Logic.I.
  split;first exact:hx.
  move=>i;rewrite ffunE;case hSide:(a i x<=c i)=>//.
  have hStrict:c i<a i x by rewrite ltNge hSide.
  exact:ltW hStrict.
Qed.

(** Source for [polyhedral_arrangement_intersection_cut]:
    distinct original sign regions intersect only on one
    of their separating affine cuts, supporting the exact
    lower-plane intersection clause in 4.1.32, p. 393. *)
Theorem polyhedral_arrangement_intersection_cut (R:realType) m q
    (W:set (R_n R m)) (a:'I_q->Hom (R_n R m) R^o) (c:'I_q->R)
    (s t:{ffun 'I_q->bool}):s!=t->
  exists i,s i!=t i /\
    (@polyhedral_arrangement_region R m q W a c s `&`
      @polyhedral_arrangement_region R m q W a c t) `<=` [set x|a i x=c i].
Proof.
move=>hDistinct.
have [i hi]:exists i,s i!=t i.
  apply:contrapT=>hNone; apply:(elimN eqP hDistinct); apply/ffunP=>i.
  case:(eqVneq (s i) (t i))=>// hNe; exfalso; apply:hNone; by exists i.
exists i;split;first exact:hi.
move=>x [[_ hS] [_ hT]].
have hs:=hS i;have ht:=hT i.
case hSi:(s i);case hTi:(t i);rewrite ?hSi ?hTi in hi hs ht=>//.
- apply/eqP;by rewrite eq_le hs ht.
- apply/eqP;by rewrite eq_le ht hs.
Qed.

(** Source for [polyhedral_arrangement_unique_off_cuts]:
    outside the finitely many cutting hyperplanes an original
    base point belongs to exactly one closed region,
    supporting the variation partition in the final proposition
    of 4.1.32, p. 393. No boundary nullity is
    assumed in this purely geometric statement. *)
Theorem polyhedral_arrangement_unique_off_cuts (R:realType) m q
    (W:set (R_n R m)) (a:'I_q->Hom (R_n R m) R^o) (c:'I_q->R) x:
  W x->(forall i,a i x!=c i)->
  exists s,@polyhedral_arrangement_region R m q W a c s x /\
    forall t,@polyhedral_arrangement_region R m q W a c t x->t=s.
Proof.
move=>hx hOff.
have hCovered:(\bigcup_s (@polyhedral_arrangement_region R m q W a c s)) x.
  by rewrite polyhedral_arrangement_cover.
move:hCovered=>[s _ hS];exists s;split;first exact:hS.
move=>t hT; case:(eqVneq t s)=>[hEqual|hDistinct]; first exact hEqual.
exfalso.
have[i [_ hCut]]:=@polyhedral_arrangement_intersection_cut R m q W a c t s hDistinct.
have hEquality:=hCut x (conj hT hS).
by move:(hOff i);rewrite hEquality eqxx.
Qed.

(** Source for [polyhedral_arrangement_pairwise_planes]:
    when the original cuts are affine (m-1)-planes,
    every two distinct common regions meet in such a
    plane, the precise geometric clause of 4.1.32, p. 393.
    The supplied planes are actual original cutting loci. *)
Theorem polyhedral_arrangement_pairwise_planes (R:realType) j q
    (W:set (R_n R j.+1)) (a:'I_q->Hom (R_n R j.+1) R^o) (c:'I_q->R):
  (forall i,@is_affine_subspace_dim R (R_n R j.+1) j [set x|a i x=c i])->
  forall s t:{ffun 'I_q->bool},s!=t->
    exists P:set (R_n R j.+1),
      @is_affine_subspace_dim R (R_n R j.+1) j P /\
      (@polyhedral_arrangement_region R j.+1 q W a c s `&`
        @polyhedral_arrangement_region R j.+1 q W a c t) `<=` P.
Proof.
move=>hPlanes s t hDistinct.
have[i [_ hCut]]:=@polyhedral_arrangement_intersection_cut R j.+1 q W a c s t hDistinct.
exists [set x|a i x=c i];split;first exact:hPlanes i.
exact:hCut.
Qed.
