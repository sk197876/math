(** Federer (1969), 4.1.32, p. 393: degrees above
    the ambient dimension give only the zero current, hence
    the original empty convex-cell decomposition. Reuse the
    earlier above-dimension theorem and preserve the empty
    family instead of selecting an impossible affine plane.
     *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentAboveDimension
  PolyhedralCellDecompositionUP PolyhedralCellDecompositionEmpty.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [integral_cell_decomposition_above_dimension]: the
    original final positive-degree assertion in the trivial case
    m>n, Federer 4.1.32, p. 393. In particular, all positive
    degrees in zero ambient dimension use the empty family. *)
Theorem integral_cell_decomposition_above_dimension (R:realType)
    (h2:(1+1:R)!=0) n j
    (T:@current_space R h2 n (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) j.+1):
  (n<j.+1)%N->exists q,exists r:'I_q->nat,exists S:'I_q->
    @current_space R h2 n (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) j.+1,
    @is_integral_convex_cell_decomposition R h2 n j T q r S.
Proof.
move=>hDegree.
have hZero:=@current_above_dimension R h2 n j.+1 hDegree (fun _=>True)
  (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
    (inner_norm (@euclidean_inner_productP R n)) x) T.
rewrite hZero;exists 0%N,(fun _:'I_0=>0%N),(fun _:'I_0=>0).
exact:integral_convex_cell_decomposition_empty.
Qed.

(** Source for [real_cell_decomposition_above_dimension]: the same
    original high-degree case with positive real coefficients,
    required by the final paragraph of 4.1.32, p. 393. Empty
    families require no coefficient, cell or lower-dimensional plane. *)
Theorem real_cell_decomposition_above_dimension (R:realType)
    (h2:(1+1:R)!=0) n j
    (T:@current_space R h2 n (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) j.+1):
  (n<j.+1)%N->exists q,exists r:'I_q->R,exists S:'I_q->
    @current_space R h2 n (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) j.+1,
    @is_real_convex_cell_decomposition R h2 n j T q r S.
Proof.
move=>hDegree.
have hZero:=@current_above_dimension R h2 n j.+1 hDegree (fun _=>True)
  (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
    (inner_norm (@euclidean_inner_productP R n)) x) T.
rewrite hZero;exists 0%N,(fun _:'I_0=>(0:R)),(fun _:'I_0=>0).
exact:real_convex_cell_decomposition_empty.
Qed.
