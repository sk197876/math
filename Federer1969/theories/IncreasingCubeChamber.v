(** Federer (1969), 4.1.32, p. 393: the
    increasing coordinate chamber is the full hull of
    the distinguished simplex in the earlier cube/prism
    formula of 4.1.11, p. 366. The finite convex
    combination proof uses successive coordinate differences.
    These are geometric laws only; the actual current
    normalization is proved separately by restricting the
    original cube identity.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology lra.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerConvex
  HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanScalarCoordinateMaps ConvexHull ConvexFiniteCombinations
  PolyhedralCurrentGenerators PolyhedralSimplexUnion PolyhedralConvexCellDefinitions
  CompactPolyhedralFiniteIndex IncreasingCubeVertices.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [increasing_cube_chamber]: the original
    increasing-path simplex occupies the cube chamber
    1>=x_1>=...>=x_m>=0, supporting 4.1.32, p. 393,
    by the cube decomposition of 4.1.11, p. 366.
    The empty coordinate family gives all of R^0. *)
Definition increasing_cube_chamber (R:realType) m:set (R_n R m):=
  [set x|(forall i,0<=x i<=1) /\
    forall i k:'I_m,(i<=k)%N->x k<=x i].

(** Source for [increasing_cube_chamber_convex]: each original
    coordinate order and bound is convex, supporting the
    literal convex-cell region used in 4.1.32, p. 393. *)
Lemma increasing_cube_chamber_convex (R:realType) m:
  is_inner_convex (@increasing_cube_chamber R m).
Proof.
move=>x y [hx hXOrder] [hy hYOrder] t ht0 ht1.
have h1t : 0<=1-t by rewrite subr_ge0.
split.
- move=>i;have [hx0 hx1]:=andP (hx i);have [hy0 hy1]:=andP (hy i).
  rewrite !ffunE;apply/andP;split.
  + exact: addr_ge0 (mulr_ge0 h1t hx0) (mulr_ge0 ht0 hy0).
  + have h:=lerD (ler_wpM2l h1t hx1) (ler_wpM2l ht0 hy1).
    by rewrite !mulr1 subrK in h.
- move=>i k hik;rewrite !ffunE.
  exact: lerD (ler_wpM2l h1t (@hXOrder i k hik)) (ler_wpM2l ht0 (@hYOrder i k hik)).
Qed.

(** Source for [cube_chamber_reverse_telescope]: the old
    finite telescoping sum gives successive coordinate
    differences, supporting the convex coefficients in
    4.1.32, p. 393. This is the reversed form
    of the already available additive telescope law. *)
Local Lemma cube_chamber_reverse_telescope (R:realType) (y:nat->R) p m:
  (p<=m)%N->(\sum_(p<=i<m) (y i-y i.+1))=y p-y m.
Proof.
move=>hpm.
have hSigns:(\sum_(p<=i<m) (y i-y i.+1))=
    -(\sum_(p<=i<m) (y i.+1-y i)).
  rewrite -sumrN;apply:eq_bigr=>i _;by rewrite opprB.
by rewrite hSigns (@telescope_sumr R p m y hpm) opprB.
Qed.

(** Source for [increasing_cube_chamber_hull]: the original
    coordinate chamber is exactly the full vertex hull of
    0,e_1,e_1+e_2,...,sum e_i, supporting the distinguished
    literal cell in 4.1.32, p. 393. Successive
    coordinate differences are nonnegative and telescope;
    no triangulation or current identity is assumed. *)
Theorem increasing_cube_chamber_hull (R:realType) m
    (v:'I_(m.+1)->R_n R m):is_increasing_cube_vertices v->
  @polyhedral_simplex_vertex_hull R m m v=@increasing_cube_chamber R m.
Proof.
move=>hV.
pose H:=@polyhedral_simplex_vertex_hull R m m v.
have hZero:H 0.
  rewrite -(@increasing_cube_vertices_zero R m v hV).
  apply:convex_hull_includes;by exists ord0.
apply/seteqP;split.
- apply:convex_hull_least;last exact:increasing_cube_chamber_convex.
  move=>x [r <-];split.
  + move=>i;rewrite hV;case:ifP=>_;by rewrite ?lexx ?ler01.
  + move=>i k hik;rewrite !hV.
    case hi:(i<r)%N;case hk:(k<r)%N=>//;try exact:ler01.
    have hImpossible:(i<r)%N:=leq_ltn_trans hik hk.
    by rewrite hi in hImpossible.
- move=>x [hRange hOrder].
  pose coordinates:=[tuple x i|i<m].
  pose y k:=nth (0:R) coordinates k.
  have hE (i:'I_m):y (i:nat)=x i by rewrite /y /coordinates nth_mktuple.
  have hEnd:y m=0 by rewrite /y nth_default // size_tuple.
  pose coefficient (i:'I_m):=y (i:nat)-y i.+1.
  have hPositive i:0<=coefficient i.
    case:(ltnP i.+1 m)=>hNext.
    * pose k:'I_m:=Ordinal hNext.
      have hOrderIK:x k<=x i:=hOrder i k (leqnSn i).
      by rewrite /coefficient (hE i) (hE k) subr_ge0.
    * have hTail:y i.+1=0 by rewrite /y nth_default // size_tuple.
      rewrite /coefficient (hE i) hTail subr0.
      have hBounds:=andP (hRange i);exact:hBounds.1.
  have hTotal:(\sum_i coefficient i)=y 0%N.
    have hSum:=@cube_chamber_reverse_telescope R y 0%N m (leq0n m).
    rewrite big_mkord hEnd subr0 in hSum; exact hSum.
  have hAtZero:y 0%N<=1.
    case:(ltnP 0 m)=>hPositiveDimension.
    * pose i0:'I_m:=Ordinal hPositiveDimension.
      rewrite (hE i0);have hBounds:=andP (hRange i0);exact:hBounds.2.
    * have hM:m=0%N by apply/eqP;rewrite eqn_leq hPositiveDimension leq0n.
      by rewrite -hM hEnd ler01.
  have hVector:(\sum_(i:'I_m) coefficient i*:v (lift ord0 i))=x.
    apply/ffunP=>k;rewrite sum_ffunE.
    transitivity (\sum_(i<m|(k<=i)%N) coefficient i).
    * rewrite [RHS]big_mkcond;apply:eq_bigr=>i _;rewrite ffunE hV.
      have hIndices:(k<lift ord0 i)%N=(k<=i)%N.
        change ((k<i.+1)%N=(k<=i)%N);exact:ltnS.
      rewrite hIndices.
      change (coefficient i*(if (k<=i)%N then 1 else 0)=
        if (k<=i)%N then coefficient i else 0).
      by case: (k<=i)%N;rewrite ?mulr1 ?mulr0.
    * have hIndices:(\sum_(i<m|(k<=i)%N) (y i-y i.+1))=
          (\sum_(k<=i<m) (y i-y i.+1)).
        by rewrite big_geq_mkord /=.
      rewrite /coefficient hIndices
        (@cube_chamber_reverse_telescope R y (k:nat) m (ltnW (ltn_ord k))) hEnd subr0.
      exact:hE.
  have hVertices i:H (v (lift ord0 i)).
    apply:convex_hull_includes;by exists (lift ord0 i).
  have hWeights:(\sum_i coefficient i)<=1 by rewrite hTotal.
  have hIn:=@convex_subconvex_sum R (R_n R m) H
    (@convex_hull_convex R (R_n R m) _) hZero m
    (fun i=>v (lift ord0 i)) coefficient hVertices hPositive hWeights.
  by rewrite hVector in hIn.
Qed.

(** Source for [increasing_cube_chamber_polyhedral]: the
    distinguished simplex chamber is an original compact
    finite-linear-inequality region, supporting the cell
    normalization in 4.1.32, p. 393. The zero-
    dimensional chamber remains its one-point space. *)
Theorem increasing_cube_chamber_polyhedral (R:realType) m:
  @is_compact_polyhedral_region R m (@increasing_cube_chamber R m).
Proof.
have[v hV]:=@increasing_cube_vertices_exists R m.
have hCompact:@compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R m)))
    (@increasing_cube_chamber R m).
  rewrite -(@increasing_cube_chamber_hull R m v hV).
  exact:polyhedral_simplex_full_hull_compact.
pose I:finType:=[the finType of ('I_m+('I_m+('I_m*'I_m)))%type].
pose a (t:I):Hom (R_n R m) R^o:=
  match t with
  | inl i=> -(@euclidean_scalar_coordinate_map R m i)
  | inr (inl i)=>@euclidean_scalar_coordinate_map R m i
  | inr (inr (i,k))=>if (i<=k)%N
      then (@euclidean_scalar_coordinate_map R m k)-
        (@euclidean_scalar_coordinate_map R m i) else 0
  end.
pose c (t:I):R:=match t with inr (inl _)=>1|_=>0 end.
apply:(@compact_polyhedral_region_finite_index R m I
  (@increasing_cube_chamber R m) a c hCompact)=>x;split.
- move=>[hRange hOrder] [i|[i|[i k]]].
  + change (is_true (-x i<=0));rewrite oppr_le0.
    have hBounds:=andP (hRange i);exact:hBounds.1.
  + have hBounds:=andP (hRange i);exact:hBounds.2.
  + rewrite /a /c /=;case hCut:(i<=k)%N.
    * change (is_true (x k-x i<=0));rewrite subr_le0;exact:hOrder i k hCut.
    * by rewrite hom_zeroE lexx.
- move=>hSides;split.
  + move=>i;apply/andP;split.
    * have h:=hSides (inl i).
      change (is_true (-x i<=0)) in h;by rewrite oppr_le0 in h.
    * exact:hSides (inr (inl i)).
  + move=>i k hik;have h:=hSides (inr (inr (i,k))).
    rewrite /a /c /= hik in h.
    change (is_true (x k-x i<=0)) in h;by rewrite subr_le0 in h.
Qed.
