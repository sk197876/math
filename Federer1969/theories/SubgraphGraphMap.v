(** Federer (1969), 4.5.9 (1), p. 482, and its proof, p. 486: the maps
    g(x) = (x_1, ..., x_n, f(x)) of R^n into R^(n+1) and
    h(y) = (y_1, ..., y_n, y_(n+1) + f(y_1, ..., y_n)) of R^(n+1) onto
    itself.  Proved: g = h o p^*, h is a bijection with the inverse
    y |-> (y_1, ..., y_n, y_(n+1) - f(y_1, ..., y_n)), p o g = 1,
    Y_(n+1) o g = f, h{y : y_(n+1) <= 0} = {y : y_(n+1) <= f(p y)}, and
    g is locally Lipschitzian whenever f is. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric LipschitzUP EuclideanBlockCoordinates EuclideanBlockLinear
  EuclideanMetricProduct EuclideanBlockLinearMaps NormalTopSlab.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphGraphMap.
Variable R : realType.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation join := (@euclidean_block_join R n 1).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).

(** Source for [subgraph_join_projection]: p(y_1, ..., y_(n+1)) =
    (y_1, ..., y_n), Federer 4.5.8, p. 481, on a block join (2.6.5,
    p. 120); used for 4.5.9 (1), p. 486.  Supporting lemma. *)
Lemma subgraph_join_projection (u : Z) (v : R_n R 1) : p (join (u, v)) = u.
Proof. by apply/ffunP => i; rewrite /= ffunE euclidean_block_join_left. Qed.

(** Source for [subgraph_join_height]: Y_(n+1)(y) = y_(n+1), Federer
    4.5.8, p. 481, on a block join (2.6.5, p. 120); used for 4.5.9 (1),
    p. 486.  Supporting lemma. *)
Lemma subgraph_join_height (u : Z) (v : R_n R 1) : Y (join (u, v)) = v ord0.
Proof. by rewrite normal_top_height_value euclidean_block_join_right. Qed.

(** Source for [subgraph_join_split]: y = (p(y), y_(n+1)) for y in
    R^(n+1), the block identification of Federer 2.6.5, p. 120, used
    with p and Y_(n+1) of 4.5.8, p. 481.  Supporting lemma. *)
Lemma subgraph_join_split (y : X) : join (p y, [ffun => Y y]) = y.
Proof.
rewrite -[RHS]euclidean_block_splitK /euclidean_block_split.
congr (join (_, _)); apply/ffunP => i; rewrite !ffunE //.
by rewrite normal_top_height_value (ord1 i).
Qed.

Variable f : Z -> R.

(** Source for [subgraph_graph_map]: "g : R^n -> R^(n+1), g(x) = (x_1,
    ..., x_n, f(x)) for x in R^n", Federer 4.5.9 (1), p. 482.
    Definition. *)
Definition subgraph_graph_map (x : Z) : X := join (x, [ffun => f x]).

(** Source for [subgraph_shear]: "h(y) = (y_1, ..., y_n, y_(n+1) +
    f(y_1, ..., y_n)) for y in R^(n+1)", Federer 4.5.9, proof of (1),
    p. 486.  Definition. *)
Definition subgraph_shear (y : X) : X := join (p y, [ffun => Y y + f (p y)]).

(** Source for [subgraph_shear_inverse]: the inverse y |-> (y_1, ...,
    y_n, y_(n+1) - f(y_1, ..., y_n)) of the homeomorphism h of Federer
    4.5.9, proof of (1), p. 486.  Definition (supplied proof detail). *)
Definition subgraph_shear_inverse (y : X) : X :=
  join (p y, [ffun => Y y - f (p y)]).

(** Source for [subgraph_graph_projection]: "p o g = 1_(R^n)", Federer
    4.5.9, p. 486, last paragraph.  Direct formalisation. *)
Lemma subgraph_graph_projection x : p (subgraph_graph_map x) = x.
Proof. exact: subgraph_join_projection. Qed.

(** Source for [subgraph_graph_height]: "Y_(n+1) o g = f", Federer
    4.5.9, p. 487 (from the definition of g, p. 482).  Direct
    formalisation. *)
Lemma subgraph_graph_height x : Y (subgraph_graph_map x) = f x.
Proof. by rewrite subgraph_join_height ffunE. Qed.

(** Source for [subgraph_shear_projection]: p o h = p, Federer 4.5.9,
    proof of (1), p. 486 (definition of h).  Supporting lemma. *)
Lemma subgraph_shear_projection y : p (subgraph_shear y) = p y.
Proof. exact: subgraph_join_projection. Qed.

(** Source for [subgraph_shear_height]: Y_(n+1)(h(y)) = y_(n+1) +
    f(p(y)), Federer 4.5.9, proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_shear_height y : Y (subgraph_shear y) = Y y + f (p y).
Proof. by rewrite subgraph_join_height ffunE. Qed.

(** Source for [subgraph_shearK]: h is univalent, with left inverse
    y |-> y - f(p y) e_(n+1), Federer 4.5.9, proof of (1), p. 486
    ("homeomorphism of R^(n+1) onto R^(n+1)").  Supplied proof
    detail. *)
Lemma subgraph_shearK : cancel subgraph_shear subgraph_shear_inverse.
Proof.
move=> y; rewrite /subgraph_shear_inverse subgraph_shear_projection.
rewrite subgraph_shear_height addrK; exact: subgraph_join_split.
Qed.

(** Source for [subgraph_shear_inverseK]: h maps R^(n+1) onto
    R^(n+1), Federer 4.5.9, proof of (1), p. 486.  Supplied proof
    detail. *)
Lemma subgraph_shear_inverseK : cancel subgraph_shear_inverse subgraph_shear.
Proof.
move=> y; rewrite /subgraph_shear /subgraph_shear_inverse.
rewrite subgraph_join_projection subgraph_join_height ffunE subrK.
exact: subgraph_join_split.
Qed.

(** Source for [subgraph_shear_section]: "g = h o p^*", Federer 4.5.9,
    proof of (1), p. 486, with p^*(x) = (x, 0) (the adjoint of p,
    1.7.4, p. 31).  Direct formalisation. *)
Lemma subgraph_shear_section x :
  subgraph_shear (@euclidean_first_injection R n 1 x) = subgraph_graph_map x.
Proof.
rewrite /subgraph_shear /euclidean_first_injection subgraph_join_projection.
by rewrite subgraph_join_height ffunE add0r.
Qed.

(** Source for [subgraph_shear_halfspace]: h{y : y_(n+1) <= 0} = {y :
    y_(n+1) <= f(y_1, ..., y_n)}, Federer 4.5.9, proof of (1), p. 486
    ("observe that G = h{y : y_(n+1) <= 0}", with mu = f).  Supporting
    lemma. *)
Lemma subgraph_shear_halfspace :
  subgraph_shear @` [set y | Y y <= 0] = [set y | Y y <= f (p y)].
Proof.
apply/seteqP; split => y.
- move=> [z hz <-].
  change (Y (subgraph_shear z) <= f (p (subgraph_shear z))).
  by rewrite subgraph_shear_height subgraph_shear_projection gerDr.
- move=> hy; exists (subgraph_shear_inverse y); last first.
    exact: subgraph_shear_inverseK.
  change (Y (subgraph_shear_inverse y) <= 0).
  rewrite /subgraph_shear_inverse subgraph_join_height ffunE.
  by rewrite subr_le0.
Qed.

(** Source for [subgraph_graph_map_difference]: g(y) - g(z) = (y - z,
    f(y) - f(z)), Federer 4.5.9 (1), p. 482 (linearity of the block
    identification, 2.6.5, p. 120).  Supporting lemma. *)
Lemma subgraph_graph_map_difference y z :
  subgraph_graph_map y - subgraph_graph_map z =
    join (y - z, [ffun => f y - f z]).
Proof.
rewrite /subgraph_graph_map -euclidean_block_join_difference.
congr join; congr (_, _); by apply/ffunP => i; rewrite !ffunE.
Qed.

(** Source for [federer_4_5_9_1_lipschitz]: "If f : R^n -> R is
    locally Lipschitzian ..., then g is locally Lipschitzian", Federer
    4.5.9 (1), p. 482: |g(y) - g(z)| <= (1 + M) |y - z| whenever
    |f(y) - f(z)| <= M |y - z| (2.2.7, p. 64).  Direct formalisation
    (first conclusion of (1)). *)
Lemma federer_4_5_9_1_lipschitz :
  @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
    (real_norm_metric_space hNA) setT f ->
  @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
    (real_norm_metric_space hNX) setT subgraph_graph_map.
Proof.
move=> hf x _; have [V [hV [M [hM [hM0 hfM]]]]] := hf x Logic.I.
exists V; split => //; exists (1 + M); split; first by rewrite addr_gt0.
split; first by rewrite addr_ge0.
move=> y z hy hz; have := hfM y z hy hz.
rewrite !real_norm_metric_distanceE subgraph_graph_map_difference.
move=> hfyz; set a := NZ (y - z).
have ha : 0 <= a by exact: inner_norm_nonnegative.
have hb : 0 <= `|f y - f z| by [].
rewrite -(@ler_pXn2r _ 2) //; last first.
  by rewrite nnegrE mulr_ge0 // addr_ge0.
- by rewrite nnegrE inner_norm_nonnegative.
rewrite inner_norm_sqr euclidean_block_join_inner /=.
have -> : euclidean_inner_product (y - z) (y - z) = a ^+ 2.
  by rewrite /a inner_norm_sqr.
rewrite {1}/euclidean_inner_product big_ord1 !ffunE.
rewrite exprMn sqrrD expr1n mul1r.
have hfa : (f y - f z) * (f y - f z) <= M ^+ 2 * a ^+ 2.
  rewrite -expr2 -real_normK ?num_real // -exprMn.
  by rewrite (@ler_pXn2r _ 2) // nnegrE mulr_ge0.
have hMa : 0 <= M *+ 2 * a ^+ 2.
  by rewrite mulr_ge0 ?exprn_ge0 // mulrn_wge0.
rewrite [(1 + _ + _) * _]mulrDl [(1 + _) * _]mulrDl mul1r -addrA lerD2l.
by rewrite -[X in X <= _]add0r; apply: lerD.
Qed.

End SubgraphGraphMap.
