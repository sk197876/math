(** Federer (1969), 4.5.9, proof of (1), p. 486: the bounded box used to
    localise "G = h{y : y_(n+1) <= 0}".  For r > 0, f~ = f o pi_r
    ([subgraph_lipschitz_modification]) and c with |f(x)| + r <= c for
    |x| < r, the closed box A = [-r, r]^n x [-c, 0] satisfies
    y in h~(A) <-> y in G whenever |y| < r, where h~ is the shear of
    f~.  Such c exists for locally Lipschitzian f.  Supplied proof
    detail (the localisation of the proof of (1)). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric LipschitzUP EuclideanLebesgueBoxes ClosedCoordinateBoxConvex
  EuclideanCoordinateMetric EuclideanBlockCoordinates NormalTopSlab
  SubgraphCurrentHead SubgraphGraphMap SubgraphLipschitzRegion
  SubgraphShearLipschitz SubgraphLipschitzModification.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphBoxRegion.
Variable R : realType.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation join := (@euclidean_block_join R n 1).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
  (real_norm_metric_space hNA) setT f.
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation ft := (subgraph_lipschitz_modification f r).

(** Source for [subgraph_box_height_exists]: a bound c with |f(x)| + r
    <= c for |x| < r, needed for the box Q x [-c, 0] in Federer 4.5.9,
    proof of (1), p. 486; f is bounded on B(0, r) since f = f~ there
    and f~ is Lipschitzian.  Supporting lemma (supplied proof
    detail). *)
Lemma subgraph_box_height_exists :
  exists c, forall x, NZ x < r -> `|f x| + r <= c.
Proof.
have [L [hL0 hL]] := subgraph_lipschitz_modification_lipschitz hLip hr.
exists (`|f 0| + L * r + r) => x hx; rewrite lerD2r.
have h0 : NZ 0 <= r by rewrite inner_norm0 ltW.
rewrite -(subgraph_lipschitz_modification_agree f (ltW hx)).
rewrite -(subgraph_lipschitz_modification_agree f h0).
have := hL x 0; rewrite subr0 => hx0.
have hLr : L * NZ x <= L * r.
  by apply: ler_pM; rewrite ?inner_norm_nonnegative ?(ltW hx).
apply: (le_trans (y := `|ft 0| + `|ft x - ft 0|)).
  by have := ler_normD (ft 0) (ft x - ft 0); rewrite [ft 0 + _]addrC subrK.
by rewrite lerD2l (le_trans hx0 hLr).
Qed.

Variable c : R.
Hypothesis hc : forall x, NZ x < r -> `|f x| + r <= c.

(** Source for [subgraph_box_lower]: the corner (-r, ..., -r, -c) of
    the box [-r, r]^n x [-c, 0] localising Federer 4.5.9, proof of (1),
    p. 486.  Definition (supplied proof detail). *)
Definition subgraph_box_lower : X := join ([ffun => - r], [ffun => - c]).

(** Source for [subgraph_box_upper]: the corner (r, ..., r, 0) of the
    box [-r, r]^n x [-c, 0] localising Federer 4.5.9, proof of (1),
    p. 486.  Definition (supplied proof detail). *)
Definition subgraph_box_upper : X := join ([ffun => r], [ffun => 0]).

Local Notation A := (closed_coordinate_box subgraph_box_lower
  subgraph_box_upper).

(** Source for [subgraph_box_mem]: y in [-r, r]^n x [-c, 0] iff
    -r <= y_i <= r for i <= n and -c <= y_(n+1) <= 0, Federer 4.5.9,
    proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_box_mem (y : X) :
  A y <-> (forall i, - r <= p y i <= r) /\ - c <= Y y <= 0.
Proof.
rewrite -{1}(subgraph_join_split y).
rewrite /closed_coordinate_box /euclidean_coordinate_box /=.
rewrite /subgraph_box_lower /subgraph_box_upper.
split => [hk | [hu ht] k].
  split; first move=> i.
    by have := hk (lshift 1 i); rewrite !euclidean_block_join_left /= !ffunE.
  by have := hk (rshift n ord0); rewrite !euclidean_block_join_right /= !ffunE.
case: (split_ordP k) => j ->.
  rewrite !euclidean_block_join_left /= !ffunE.
  by have := hu j; rewrite /= !ffunE.
by move: ht; rewrite !euclidean_block_join_right !ffunE.
Qed.

(** Source for [subgraph_box_region]: y in h~(A) iff y in G = {y :
    y_(n+1) <= f(y_1, ..., y_n)} whenever |y| < r, Federer 4.5.9, proof
    of (1), p. 486 ("observe that G = h{y : y_(n+1) <= 0}", localised to
    U(0, r) by f~ = f on B(0, r) and the choice of c).  Supporting
    lemma (supplied proof detail). *)
Lemma subgraph_box_region (y : X) : NX y < r ->
  (subgraph_shear ft @` A) y <-> subgraph_current_region f y.
Proof.
move=> hy; rewrite /subgraph_current_region.
change ((subgraph_shear ft @` A) y <->
  ((Y y)%:E <= subgraph_current_upper f (p y))%E).
rewrite subgraph_lipschitz_upper // lee_fin.
have hpy : NZ (p y) < r := le_lt_trans (subgraph_projection_norm y) hy.
have hft : ft (p y) = f (p y).
  by rewrite subgraph_lipschitz_modification_agree // ltW.
split => [[z /subgraph_box_mem [_ /andP [_ hz]] hzy] | hY].
  have hpz : p z = p y by rewrite -hzy subgraph_shear_projection.
  rewrite -hzy subgraph_shear_height subgraph_shear_projection hpz hft.
  by rewrite gerDr.
exists (subgraph_shear_inverse ft y); last exact: subgraph_shear_inverseK.
apply/subgraph_box_mem; rewrite /subgraph_shear_inverse.
rewrite subgraph_join_projection subgraph_join_height ffunE hft.
split.
  move=> i; have := euclidean_coordinate_norm_bound i (p y).
  by rewrite -ler_norml => hi; apply: (le_trans hi); exact: ltW.
rewrite subr_le0 hY andbT.
have hYy : `|Y y| < r.
  rewrite normal_top_height_value.
  exact: le_lt_trans (euclidean_coordinate_norm_bound _ y) hy.
have hfp := hc hpy.
have h1 := ler_norm (f (p y)).
move: hYy; rewrite ltr_norml => /andP [h3 _].
apply: (le_trans (y := - r - `|f (p y)|)).
  by rewrite -opprD lerN2 addrC.
by apply: lerD; [exact: ltW h3 | rewrite lerN2].
Qed.

End SubgraphBoxRegion.
