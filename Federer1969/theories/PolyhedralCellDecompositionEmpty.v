(** Federer (1969), 4.1.32, p. 393: the
    original zero chain has the empty finite
    convex-cell decomposition, with zero mass and
    vacuous pairwise intersection condition. It requires
    no selected cell, point or affine plane.
    Both positive-degree specifications are retained.
     *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentMassFiniteAlgebra
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentMassSealed CurrentMassBasic PolyhedralCellDecompositionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [integral_convex_cell_decomposition_empty]:
    the integral zero-chain case of the final
    proposition in 4.1.32, p. 393, in
    each positive degree and every ambient dimension. *)
Theorem integral_convex_cell_decomposition_empty (R:realType)
    (h2:(1+1:R)!=0) n j:
  @is_integral_convex_cell_decomposition R h2 n j 0 0%N
    (fun _:'I_0=>0%N)
    (fun _:'I_0=>0:@current_space R h2 n (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) j.+1).
Proof.
constructor.
- move=>i;have:=ltn_ord i;by rewrite ltn0.
- move=>i;have:=ltn_ord i;by rewrite ltn0.
- by rewrite big_ord0.
- by rewrite current_mass_zero big_ord0.
- move=>i;have:=ltn_ord i;by rewrite ltn0.
Qed.

(** Source for [real_convex_cell_decomposition_empty]:
    the original empty real-cell representation of
    zero, required by the final paragraph of
    4.1.32, p. 393. No positive coefficient
    or nonempty-cell witness is manufactured. *)
Theorem real_convex_cell_decomposition_empty (R:realType)
    (h2:(1+1:R)!=0) n j:
  @is_real_convex_cell_decomposition R h2 n j 0 0%N
    (fun _:'I_0=>(0:R))
    (fun _:'I_0=>0:@current_space R h2 n (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) j.+1).
Proof.
constructor.
- move=>i;have:=ltn_ord i;by rewrite ltn0.
- move=>i;have:=ltn_ord i;by rewrite ltn0.
- by rewrite big_ord0.
- by rewrite current_mass_zero big_ord0.
- move=>i;have:=ltn_ord i;by rewrite ltn0.
Qed.
