(** Menne (2010), proof of Lemma 3.11, p. 385. The Hausdorff
    limit of the offset graphs preserves their closed pairwise
    bounds. In particular the bound from the normal projection
    makes the limiting relation the graph of a function. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals topology normedtype sequences lra.
From Federer Require Import MetricProductBackground MetricClosedBalls
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  TopologicalProductMaps Hom FiniteCoordinates DualMapHaarMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma menne_3_11_closed_pairwise_bound (R : realType) (X : metricType R)
    (F_ : nat -> set X) (F : set X) (D : set (@metric_product R X X)) :
  closed D ->
  (forall e, 0 < e -> \forall j \near \oo,
    forall p, F p -> exists q, F_ j q /\ mdist p q <= e) ->
  (forall j p q, F_ j p -> F_ j q -> D (p,q)) ->
  forall p q, F p -> F q -> D (p,q).
Proof.
move=> closed_D approach bound p q Fp Fq.
apply: contrapT=> outside.
have open_complement : open (~` D) := closed_openC closed_D.
have near_complement : nbhs ((p,q) : metric_product X X) (~` D).
  by move: open_complement; rewrite openE=> h; exact: h _ outside.
have [e e0 inside] := (metricType_numDomainType.nbhs_mdistP ((p,q):metric_product X X) (~` D)).1 near_complement.
have half0 : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
have half_e : e/2 < e by rewrite [ltRHS]splitr ltrDl.
have [j approximate] := filter_ex (approach _ half0).
have [p' [Fp' pp']] := approximate p Fp.
have [q' [Fq' qq']] := approximate q Fq.
have close : mdist ((p,q) : metric_product X X) ((p',q') : metric_product X X) < e.
  by rewrite metric_product_distanceE gt_max (le_lt_trans pp' half_e) (le_lt_trans qq' half_e).
exact: (inside _ close (bound j p' q' Fp' Fq')).
Qed.

Section MultilayerOffsetLimit.
Variables (R : realType) (n : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Z := (@metric_product R X X).
Local Notation N := (inner_norm IP).

Lemma menne_multilayer_closed_transverse_slope (P : Hom (R_n R n) (R_n R n)) (s : R) :
  closed [set p : Z | N (P (p.2-p.1)) <= s*N (p.2-p.1)].
Proof.
pose displacement (p : Z) : X := p.2-p.1.
have d_cont : continuous displacement.
  by move=> p; exact: cvgB (@second_projection_continuous X X p) (@first_projection_continuous X X p).
have P_cont : continuous (P : X -> X) := finite_linear_continuous IP IP (@coordinate_basisP R n) (hom_as_linear P).
pose gap (p : Z) : R^o := s*N (displacement p)-N (P (displacement p)).
have gap_cont : continuous gap.
  move=> p.
  have norm_cont : continuous (fun p : X => (N p : R^o)) := @norm_continuous R X.
  have ordinary := continuous_comp (d_cont p) (norm_cont _).
  have projected := continuous_comp (d_cont p) (continuous_comp (P_cont _) (norm_cont _)).
  apply: (@continuousB R R^o Z (fun q => s*N (displacement q)) (fun q => N (P (displacement q))) p) projected.
  exact: cvgM (cvg_cst s) ordinary.
have -> : [set p : Z | N (P (p.2-p.1)) <= s*N (p.2-p.1)] = gap @^-1` [set t : R^o | 0 <= t].
  by apply/seteqP; split=> p; rewrite /gap /displacement /preimage /mkset /= subr_ge0.
exact: (continuous_closedP gap).1 gap_cont _ (@closed_ge R 0).
Qed.

Variable H : set Z.

Theorem menne_3_11_limit_is_offset_graph (c : R) :
  0 < c -> (forall p q, H p -> H q -> c*mdist p.2 q.2 <= mdist p.1 q.1) ->
  exists f : X -> X, H = [set p : Z | (fst @` H) p.1 /\ f p.1 = p.2].
Proof.
move=> c0 lower.
have unique x y z : H (x,y) -> H (x,z) -> y = z.
  move=> Hxy Hxz.
  have compare := lower _ _ Hxy Hxz.
  rewrite /= mdistxx in compare.
  have zero : mdist y z <= 0.
    by rewrite -(ler_pM2l c0) mulr0.
  apply: (@mdist_positivity R X).
  by apply/le_anti/andP; split=> //; exact: mdist_ge0.
have selected x : exists y, (fst @` H) x -> H (x,y).
  case: (pselect ((fst @` H) x))=> [[[u v] Hu <-]|outside].
  - by exists v.
  - by exists (0:X)=> /outside.
have [f belongs] := choice selected.
exists f; apply/seteqP; split=> [[x y]|[x y]].
- move=> Hp; have in_X : (fst @` H) x by exists (x,y).
  split; first exact: in_X.
  exact: (unique x _ _ (belongs x in_X) Hp).
- move=> [in_X equal]; change (f x = y) in equal.
  by rewrite -equal; exact: belongs.
Qed.

End MultilayerOffsetLimit.
