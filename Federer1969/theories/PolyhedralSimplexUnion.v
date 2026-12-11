(** Federer (1969), 4.1.32, pp. 392–393:
    every original full-space oriented simplex belongs
    to the integral polyhedral compact union and its
    real span. Its finite vertex set has compact
    convex hull by the preceding compact-hull theorem.
    Empty ambient dimension is retained.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ConvexHull EuclideanCompactConvexHullAll SmoothCompactSet CurrentSpaces
  OrientedSimplexCurrentSealed PolyhedralCurrentGenerators PolyhedralCurrentAlgebra
  PolyhedralCurrentUnion PolyhedralFullSimplex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [polyhedral_simplex_full_hull_compact]: the
    complete original vertex hull is compact, supplying
    an admissible index in 4.1.32, pp. 392–393.
    No arbitrary point or enclosing box is selected. *)
Theorem polyhedral_simplex_full_hull_compact (R:realType) n m
    (v:'I_(m.+1)->R_n R n):
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (@polyhedral_simplex_vertex_hull R n m v).
Proof.
have hVertices:[set x|exists i,v i=x]=v @` setT.
  apply/seteqP;split.
  - move=>x [i <-];by exists i.
  - move=>x [i _ <-];by exists i.
rewrite /polyhedral_simplex_vertex_hull hVertices.
apply:euclidean_own_norm_compact_convex_hull_all;apply:finite_compact.
exact:finite_image v (@finite_finset [the finType of 'I_(m.+1)] setT).
Qed.

(** Source for [integral_polyhedral_simplex_union]: the
    actual ordered simplex is an original integral
    polyhedral chain in full Euclidean space, used
    for the deformation boundary in 4.1.32,
    pp. 392–393. Degenerate simplexes stay allowed. *)
Theorem integral_polyhedral_simplex_union (R:realType) (h2:(1+1:R)!=0)
    n m (v:'I_(m.+1)->R_n R n):
  @is_integral_polyhedral_current R h2 n m (fun _=>True)
    (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x)
    (@OrientedSimplexCurrent.value R h2 n m v).
Proof.
pose X:=R_n R n.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose Full:set X:=fun _=>True.
pose hFull:=fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x.
pose K:=@Build_smooth_compact_set R X NX hNX Full
  (@polyhedral_simplex_vertex_hull R n m v) (fun x hx=>Logic.I)
  (@polyhedral_simplex_full_hull_compact R n m v).
exists K.
have hGenerator:=@integral_polyhedral_current_generator R h2 n m Full hFull K v
  (fun x hx=>hx).
by rewrite polyhedral_full_simplex in hGenerator.
Qed.

(** Source for [real_polyhedral_simplex_union]: the
    actual original simplex belongs to the real
    polyhedral class as well, required by the
    last paragraph of 4.1.32, p. 393. *)
Theorem real_polyhedral_simplex_union (R:realType) (h2:(1+1:R)!=0)
    n m (v:'I_(m.+1)->R_n R n):
  @is_polyhedral_current R h2 n m (fun _=>True)
    (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x)
    (@OrientedSimplexCurrent.value R h2 n m v).
Proof.
apply:integral_polyhedral_union_is_polyhedral.
exact:integral_polyhedral_simplex_union.
Qed.
