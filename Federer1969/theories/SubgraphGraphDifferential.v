(** Federer (1969), 4.5.9, proof of (1), p. 486: the differential of
    g(x) = (x, f(x)) and its Jacobian.  If Df(x) exists, then Dg(x)
    exists, "D_i g(x) = e_i + D_i f(x) e_(n+1)" for i = 1, ..., n, and
    "[J_n g(x)]^2 = 1 + sum_i [D_i f(x)]^2". *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric InnerProductUP
  InnerNorm HilbertFormCompactness NormDifferentialUP
  NormDifferentialArithmetic
  NormDifferentialLinear NormSourceChart GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanBlockCoordinates
  EuclideanBlockLinear EuclideanBlockLinearMaps EuclideanCartesianLinear
  CurrentEuclideanLinearSmooth EuclideanLinearJacobian JacobianUP
  NormalTopSlab SubgraphGraphMap SubgraphJacobianLinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SubgraphGraphDifferential.
Variable R : realType.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation c := (@coordinate_basis R n).
Local Notation iota := (@euclidean_first_injection_map R n 1).

(** Source for [subgraph_vertical_linear]: t |-> t e_(n+1) is linear;
    the vector e_(n+1) of "D_i g(x) = e_i + D_i f(x) e_(n+1)", Federer
    4.5.9, proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_vertical_linear :
  linear (fun t : R^o => @euclidean_last_injection R n 1 [ffun => t]).
Proof.
move=> a s t; rewrite -euclidean_last_injection_linear; congr (_ _).
by apply/ffunP => i; rewrite !ffunE.
Qed.

(** Source for [subgraph_vertical]: the linear map t |-> t e_(n+1) of
    R into R^(n+1), Federer 4.5.9, proof of (1), p. 486.
    Definition. *)
Definition subgraph_vertical : Hom R^o X :=
  @HomMap R R^o X _ (introT (asboolP _) subgraph_vertical_linear).

(** Source for [subgraph_verticalE]: t e_(n+1) = (0, t), Federer
    4.5.9, proof of (1), p. 486 (block identification 2.6.5, p. 120).
    Supporting lemma. *)
Lemma subgraph_verticalE t :
  subgraph_vertical t = @euclidean_block_join R n 1 (0, [ffun => t]).
Proof. by []. Qed.

(** Source for [subgraph_vertical_map_projection]: p(t e_(n+1)) = 0,
    Federer 4.5.8, p. 481, as used in 4.5.9, proof of (1), p. 486.
    Supporting lemma. *)
Lemma subgraph_vertical_map_projection t : p (subgraph_vertical t) = 0.
Proof.
by rewrite subgraph_verticalE subgraph_join_projection.
Qed.

(** Source for [subgraph_vertical_map_height]: Y_(n+1)(t e_(n+1)) = t,
    Federer 4.5.8, p. 481, as used in 4.5.9, proof of (1), p. 486.
    Supporting lemma. *)
Lemma subgraph_vertical_map_height t : Y (subgraph_vertical t) = t.
Proof.
by rewrite subgraph_verticalE subgraph_join_height ffunE.
Qed.

(** Source for [subgraph_vertical_norm]: |t e_(n+1)| = |t|, Federer
    4.5.9, proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_vertical_norm t : NX (subgraph_vertical t) = `|t|.
Proof.
apply/eqP; rewrite -(@eqrXn2 _ 2) ?inner_norm_nonnegative //.
rewrite inner_norm_sqr subgraph_height_inner_split.
rewrite subgraph_vertical_map_projection subgraph_vertical_map_height.
by rewrite /euclidean_inner_product big1 ?add0r ?real_normK ?num_real //
  => i _; rewrite ffunE mul0r.
Qed.

(** Source for [subgraph_graph_split]: g(x) = (x, 0) + f(x) e_(n+1),
    Federer 4.5.9 (1), p. 482, and its proof, p. 486.  Supporting
    lemma. *)
Lemma subgraph_graph_split (f : Z -> R) x :
  subgraph_graph_map f x = iota x + subgraph_vertical (f x).
Proof. by rewrite /subgraph_graph_map euclidean_block_join_sum. Qed.

(** Source for [subgraph_graph_differential]: "D_i g(x) = e_i + D_i
    f(x) e_(n+1)", Federer 4.5.9, proof of (1), p. 486: wherever Df(x)
    exists, Dg(x) = (v |-> (v, 0)) + e_(n+1) Df(x) (3.1.1, p. 209).
    Supporting lemma. *)
Lemma subgraph_graph_differential (f : Z -> R) x (D : Hom Z R^o) :
  has_norm_differential NZ NA setT f x D ->
  has_norm_differential NZ NX setT (subgraph_graph_map f) x
    (iota + hom_comp subgraph_vertical D).
Proof.
move=> hD.
have hV : norm_bounded_linear NA NX subgraph_vertical.
  by exists 1; split=> // t; rewrite subgraph_vertical_norm mul1r.
have hI := @norm_differential_linear R Z X NZ NX
  (inner_norm_real_norm (@euclidean_inner_productP R n)) hNX setT x iota
  (norm_differential_interior hD) (current_euclidean_linear_bounded iota).
have hF := norm_differential_linear_postcompose
  (inner_norm_real_norm (@euclidean_inner_productP R n))
  (@scalar_absolute_value_norm R) hNX hD hV.
have hS := norm_differential_add hNX hI hF.
have -> : subgraph_graph_map f = fun y => iota y + subgraph_vertical (f y).
  by apply: funext => y; rewrite subgraph_graph_split.
exact: hS.
Qed.

(** Source for [subgraph_graph_jacobian]: "[J_n g(x)]^2 = 1 + sum_i
    [D_i f(x)]^2" for every x at which Df(x) exists, Federer 4.5.9,
    proof of (1), p. 486; J_n g(x) is the Jacobian of 3.2.1, p. 241.
    Supporting lemma. *)
Lemma subgraph_graph_jacobian (f : Z -> R) x (D : Hom Z R^o) :
  has_norm_differential NZ NA setT f x D ->
  has_euclidean_jacobian n setT (subgraph_graph_map f) x
    (Num.sqrt (1 + \sum_i (D (c i) : R) ^+ 2)).
Proof.
move=> hD; exists (iota + hom_comp subgraph_vertical D).
split; first exact: subgraph_graph_differential.
have hG v : (iota + hom_comp subgraph_vertical D) v =
    @euclidean_block_join R n 1 (v, [ffun => D v]).
  by rewrite hom_addE hom_compE euclidean_block_join_sum.
have hP v : p ((iota + hom_comp subgraph_vertical D) v) = v.
  by rewrite hG subgraph_join_projection.
have hY v : Y ((iota + hom_comp subgraph_vertical D) v) = D v.
  by rewrite hG subgraph_join_height ffunE.
rewrite -(subgraph_linear_jacobian_sqr hP hY) sqrtr_sqr ger0_norm //.
exact: euclidean_linear_jacobian_nonnegative.
Qed.

End SubgraphGraphDifferential.
