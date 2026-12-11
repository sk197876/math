(** Federer (1969), 4.1.32, p. 393: the
    independent finite oriented-convex-cell decomposition
    with positive coefficients, exact mass additivity
    and pairwise support intersections in a lower
    affine plane. Positive degree is explicit here;
    the literal zero-degree source assertion is
    tested separately. No triangulation or refinement
    construction occurs in these specifications.
     *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AffineSubspaceSpace CurrentSpaces CurrentSupportGeometry CurrentMassSealed
  PolyhedralConvexCellDefinitions.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralCellDecompositionUP.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation m:=j.+1.
Local Notation Full:=(fun _:R_n R n=>True).
Local Notation hFull:=(fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R
  (R_n R n) (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation C:=(@current_space R h2 n Full hFull m).
Local Notation M:=(@CurrentMass.value R h2 n m Full hFull).
Local Notation support:=(@current_support R h2 n Full hFull m).

(** Source for [is_integral_convex_cell_decomposition]:
    the original final positive-degree assertion of
    4.1.32, p. 393: positive integer r_i,
    actual oriented convex cells S_i, exact sum
    and mass sum, and pairwise intersections carried
    by an (m-1)-plane. Empty finite families are
    permitted for the zero current. *)
Record is_integral_convex_cell_decomposition (T:C) q
    (r:'I_q->nat) (S:'I_q->C):Prop:={
  (** Source: r_i are positive integers,
      4.1.32, p. 393, final decomposition. *)
  integral_cell_coefficient_positive:forall i,(0<r i)%N;
  (** Source: S_i are actual oriented convex
      cells as defined immediately above, 4.1.32,
      p. 393. *)
  integral_cell_member:forall i,@is_oriented_convex_cell R h2 n m (S i);
  (** Source: the literal original finite current
      equality T=sum_i r_i S_i, 4.1.32, p. 393. *)
  integral_cell_current_sum:T=\sum_i (r i)%:R*:S i;
  (** Source: exact original mass additivity,
      M(T)=sum_i r_i M(S_i), 4.1.32, p. 393. *)
  integral_cell_mass_sum:M T=(\sum_i ((r i)%:R:R)%:E*M (S i))%E;
  (** Source: for distinct cells, the support
      intersection lies in an (m-1)-plane, 4.1.32,
      p. 393, final sentence of the decomposition. *)
  integral_cell_pairwise_intersection:forall i k,i!=k->
    exists P:set (R_n R n),@is_affine_subspace_dim R (R_n R n) j P /\
      (support (S i) `&` support (S k)) `<=` P
}.

(** Source for [is_real_convex_cell_decomposition]: the
    same original last proposition for real polyhedral
    chains, with arbitrary positive real coefficients,
    exactly the final paragraph of 4.1.32,
    p. 393. All current, mass and support
    clauses are retained independently of a construction. *)
Record is_real_convex_cell_decomposition (T:C) q
    (r:'I_q->R) (S:'I_q->C):Prop:={
  (** Source: permit arbitrary positive real r_i,
      4.1.32, p. 393, final paragraph. *)
  real_cell_coefficient_positive:forall i,0<r i;
  (** Source: retain actual oriented convex cells
      in the real version, 4.1.32, p. 393. *)
  real_cell_member:forall i,@is_oriented_convex_cell R h2 n m (S i);
  (** Source: retain the same finite current
      equality, 4.1.32, p. 393, final paragraph. *)
  real_cell_current_sum:T=\sum_i r i*:S i;
  (** Source: retain exact mass additivity for
      real coefficients, 4.1.32, p. 393. *)
  real_cell_mass_sum:M T=(\sum_i (r i)%:E*M (S i))%E;
  (** Source: retain the original pairwise support
      intersection condition in the real version,
      4.1.32, p. 393. *)
  real_cell_pairwise_intersection:forall i k,i!=k->
    exists P:set (R_n R n),@is_affine_subspace_dim R (R_n R n) j P /\
      (support (S i) `&` support (S k)) `<=` P
}.
End PolyhedralCellDecompositionUP.
