(** Federer (1969), 4.5.9, proof of (1), p. 486: "the locally
    Lipschitzian homeomorphism h of R^(n+1) onto R^(n+1)".  If
    |f(y) - f(z)| <= L |y - z| for all y, z, then
    |h(y) - h(z)| <= (1 + L) |y - z| and |g(y) - g(z)| <= (1 + L) |y - z|.
    These global bounds serve the localisation of the proof of (1),
    which applies 4.1.25 and 4.1.26 to a Lipschitzian modification of f
    (see the handoff of agent F43 in PROGRESS.md). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology normedtype.
From mathcomp Require Import ring.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  InnerNormedTopology HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct InnerMetric EuclideanBlockCoordinates
  EuclideanBlockLinear EuclideanMetricProduct EuclideanBlockLinearMaps
  NormalTopSlab SubgraphGraphMap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphShearLipschitz.
Variable R : realType.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation W := (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation join := (@euclidean_block_join R n 1).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).

(** Source for [subgraph_join_norm_sqr]: |(u, v)|^2 = |u|^2 + v . v for
    the block identification R^(n+1) = R^n x R (2.6.5, p. 120), used for
    the maps g and h of Federer 4.5.9 (1), pp. 482 and 486.  Supporting
    lemma. *)
Lemma subgraph_join_norm_sqr (u : Z) (v : R_n R 1) :
  NX (join (u, v)) ^+ 2 = NZ u ^+ 2 + euclidean_inner_product v v.
Proof. by rewrite !inner_norm_sqr /= euclidean_block_join_inner. Qed.

(** Source for [subgraph_join_norm_le]: |(u, c)| <= |u| + |c|, Federer
    4.5.9 (1), pp. 482 and 486 (2.6.5, p. 120).  Supporting lemma. *)
Lemma subgraph_join_norm_le (u : Z) (c : R) :
  NX (join (u, [ffun => c])) <= NZ u + `|c|.
Proof.
have hu := inner_norm_nonnegative (@euclidean_inner_productP R n) u.
rewrite -(@ler_pXn2r _ 2) // ?nnegrE ?addr_ge0 ?inner_norm_nonnegative //.
rewrite subgraph_join_norm_sqr /euclidean_inner_product big_ord1 ffunE.
rewrite sqrrD -[c * c]expr2 -(real_normK (num_real c)) lerD2r.
rewrite -[X in X <= _]addr0.
by rewrite lerD2l mulrn_wge0 // mulr_ge0.
Qed.

(** Source for [subgraph_projection_norm]: |p(y)| <= |y|, Federer
    4.5.8, p. 481 (p is an orthogonal projection), used in the proof of
    4.5.9 (1), p. 486.  Supporting lemma. *)
Lemma subgraph_projection_norm (y : X) : NZ (p y) <= NX y.
Proof.
rewrite -(@ler_pXn2r _ 2) // ?nnegrE ?inner_norm_nonnegative //.
rewrite -{2}(subgraph_join_split y) subgraph_join_norm_sqr lerDl.
by rewrite /euclidean_inner_product big_ord1 ffunE -expr2 sqr_ge0.
Qed.

(** Source for [subgraph_projection_sub]: p(y) - p(z) = p(y - z), the
    linearity of p, Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma subgraph_projection_sub (y z : X) : p y - p z = p (y - z).
Proof. by apply/ffunP => i; rewrite /= !ffunE. Qed.

(** Source for [subgraph_height_sub]: Y_(n+1)(y) - Y_(n+1)(z) =
    Y_(n+1)(y - z), the linearity of Y_(n+1), Federer 4.5.8, p. 481.
    Supporting lemma. *)
Lemma subgraph_height_sub (y z : X) : Y y - Y z = Y (y - z).
Proof. by rewrite !normal_top_height_value !ffunE. Qed.

Variable f : Z -> R.
Variable L : R.
Hypothesis hL : 0 <= L.
Hypothesis hf : forall y z, `|f y - f z| <= L * NZ (y - z).

(** Source for [subgraph_shear_difference]: h(y) - h(z) = (p(y - z),
    Y_(n+1)(y - z) + f(p y) - f(p z)), Federer 4.5.9, proof of (1),
    p. 486 (definition of h).  Supporting lemma. *)
Lemma subgraph_shear_difference y z :
  subgraph_shear f y - subgraph_shear f z =
    join (p (y - z), [ffun => Y (y - z) + (f (p y) - f (p z))]).
Proof.
rewrite /subgraph_shear -euclidean_block_join_difference.
congr join; congr (_, _); first exact: subgraph_projection_sub.
apply/ffunP => i; rewrite !ffunE -subgraph_height_sub.
by rewrite opprD addrACA.
Qed.

(** Source for [subgraph_shear_lipschitz_bound]: h is Lipschitzian with
    Lip(h) <= 2 + Lip(f) when f is Lipschitzian, Federer 4.5.9, proof of
    (1), p. 486 ("the locally Lipschitzian homeomorphism h").  Supplied
    proof detail. *)
Lemma subgraph_shear_lipschitz_bound y z :
  NX (subgraph_shear f y - subgraph_shear f z) <= (2 + L) * NX (y - z).
Proof.
rewrite subgraph_shear_difference.
apply: le_trans (subgraph_join_norm_le _ _) _.
have hp := subgraph_projection_norm (y - z).
have hY : `|Y (y - z)| <= NX (y - z).
  have := subgraph_join_norm_sqr (p (y - z)) [ffun => Y (y - z)].
  rewrite subgraph_join_split /euclidean_inner_product big_ord1 ffunE.
  move=> hsq; rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative //.
  rewrite hsq real_normK ?num_real // -[Y _ * Y _]expr2 lerDr.
  by rewrite exprn_ge0 // inner_norm_nonnegative.
have hfp : `|f (p y) - f (p z)| <= L * NX (y - z).
  apply: le_trans (hf _ _) _; rewrite subgraph_projection_sub.
  exact: ler_wpM2l.
apply: le_trans (lerD hp (ler_normD _ _)) _.
rewrite (_ : (2 + L) * NX (y - z) =
  NX (y - z) + (NX (y - z) + L * NX (y - z))); last by ring.
by rewrite lerD2l; apply: lerD.
Qed.

(** Source for [subgraph_graph_lipschitz_bound]: g is Lipschitzian with
    Lip(g) <= 1 + Lip(f) when f is Lipschitzian, Federer 4.5.9 (1),
    p. 482.  Supplied proof detail. *)
Lemma subgraph_graph_lipschitz_bound y z :
  NX (subgraph_graph_map f y - subgraph_graph_map f z) <=
    (1 + L) * NZ (y - z).
Proof.
rewrite subgraph_graph_map_difference.
apply: le_trans (subgraph_join_norm_le _ _) _.
by rewrite mulrDl mul1r lerD2l.
Qed.

End SubgraphShearLipschitz.
