(** Federer (1969), 4.1.32, p. 393: the original
    standard geometric simplex is a compact finite-inequality
    region. Reuse the original finite convex-combination law
    and actual vertex hull, including dimension zero. This
    geometric adapter does not identify the separately defined
    simplex current with its Euclidean restriction; that current
    identity remains a separate step.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerConvex HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates Biorthogonal EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanScalarCoordinateMaps EuclideanSimplexVolume ConvexHull ConvexFiniteCombinations
  CurrentSimplexFrame PolyhedralCurrentGenerators PolyhedralSimplexUnion
  PolyhedralConvexCellDefinitions.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [standard_polyhedral_simplex_region]: the original
    geometric standard simplex, nonnegative coordinates with sum
    at most one, Federer 2.7.16, p. 136, used for the cell
    refinement in 4.1.32, p. 393. *)
Definition standard_polyhedral_simplex_region (R:realType) m:set (R_n R m):=
  @euclidean_standard_simplex R m.

(** Source for [standard_polyhedral_simplex_region_convex]: the
    standard geometric simplex is convex, supporting the literal
    cell model used in Federer 4.1.32, p. 393. *)
Lemma standard_polyhedral_simplex_region_convex (R:realType) m:
  is_inner_convex (@standard_polyhedral_simplex_region R m).
Proof.
move=>x y [hx hsx] [hy hsy] t ht0 ht1.
have h1t:0<=1-t by rewrite subr_ge0.
split.
- move=>i;rewrite !ffunE.
  exact: addr_ge0 (mulr_ge0 h1t (hx i)) (mulr_ge0 ht0 (hy i)).
- under eq_bigr do rewrite !ffunE.
  rewrite big_split /= -!mulr_sumr.
  have upper:=lerD (ler_wpM2l h1t hsx) (ler_wpM2l ht0 hsy).
  by rewrite !mulr1 subrK in upper.
Qed.

(** Source for [standard_polyhedral_simplex_region_hull]: the
    original finite coordinate inequalities give exactly the
    convex hull of 0,e_1,...,e_m, Federer 2.7.16, p. 136,
    as used for the oriented cells in 4.1.32, p. 393. The
    original m=0 hull is the one-point space, not empty. *)
Theorem standard_polyhedral_simplex_region_hull (R:realType) m:
  @standard_polyhedral_simplex_region R m=
    @polyhedral_simplex_vertex_hull R m m (@current_standard_simplex_vertices R m).
Proof.
pose X:=R_n R m.
pose vertices:=@current_standard_simplex_vertices R m.
pose H:=@polyhedral_simplex_vertex_hull R m m vertices.
have hZero:H 0.
  apply:convex_hull_includes;exists ord0.
  by rewrite /vertices /current_standard_simplex_vertices ordinal_cons0.
have hBasis:forall i,H (@coordinate_basis R m i).
  move=>i;apply:convex_hull_includes;exists (lift ord0 i).
  by rewrite /vertices /current_standard_simplex_vertices ordinal_consS.
apply/seteqP;split.
- move=>x [hx hs].
  have hSum:=@convex_subconvex_sum R X H (@convex_hull_convex R X _)
    hZero m (@coordinate_basis R m) (fun i=>x i) hBasis hx hs.
  by rewrite euclidean_coordinate_expansion in hSum.
- apply:convex_hull_least;last exact:standard_polyhedral_simplex_region_convex.
  move=>x [vertex <-];case:(unliftP ord0 vertex)=>[k ->|->].
  + rewrite /vertices /current_standard_simplex_vertices ordinal_consS;split.
    * move=>i;rewrite /coordinate_basis ffunE;case:ifP=>_;by rewrite ?ler01.
    * have hSum:(\sum_i (@coordinate_basis R m k) i)= 1.
        under eq_bigr do rewrite /coordinate_basis ffunE.
        by rewrite -big_mkcond /= big_pred1_eq.
      by rewrite hSum lexx.
  + rewrite /vertices /current_standard_simplex_vertices ordinal_cons0;split.
    * by move=>i;rewrite ffunE lexx.
    * by rewrite big1 ?ler01 // =>i _;rewrite ffunE.
Qed.

(** Source for [standard_simplex_coordinate_sum_covector]: the
    last original defining inequality of the standard simplex,
    sum_i x_i<=1, supporting the literal finite-inequality
    description in Federer 4.1.32, p. 393. *)
Definition standard_simplex_coordinate_sum_covector (R:realType) m:
  Hom (R_n R m) R^o.
Proof.
apply:(@HomMap R (R_n R m) R^o (fun x=>\sum_i x i)).
apply/asboolP=>c x y.
under eq_bigr do rewrite !ffunE.
change ((\sum_i (c*x i+y i)) = c*(\sum_i x i)+(\sum_i y i)).
by rewrite big_split /= -mulr_sumr.
Defined.

(** Source for [standard_polyhedral_simplex_region_is_polyhedral]:
    the original standard geometric simplex is one of the
    compact regions allowed by the fifth proposition of
    Federer 4.1.32, p. 393. This supplies a literal cell
    region without assuming any current parametrisation law. *)
Theorem standard_polyhedral_simplex_region_is_polyhedral (R:realType) m:
  @is_compact_polyhedral_region R m (@standard_polyhedral_simplex_region R m).
Proof.
split.
- rewrite standard_polyhedral_simplex_region_hull.
  exact:polyhedral_simplex_full_hull_compact.
- exists m.+1.
  exists (ordinal_cons (@standard_simplex_coordinate_sum_covector R m)
    (fun i:'I_m=> -(@euclidean_scalar_coordinate_map R m i))).
  exists (ordinal_cons (1:R) (fun _:'I_m=>0)).
  move=>x;split.
  + move=>[hx hs] i;case:(unliftP ord0 i)=>[k ->|->].
    * rewrite !ordinal_consS.
      change (is_true (-x k<=0));by rewrite oppr_le0.
    * rewrite !ordinal_cons0;exact:hs.
  + move=>hBounds;split.
    * move=>i;have h:=hBounds (lift ord0 i).
      rewrite !ordinal_consS in h.
      change (is_true (-x i<=0)) in h;by rewrite oppr_le0 in h.
    * have h:=hBounds ord0.
      rewrite !ordinal_cons0 in h;exact:h.
Qed.
