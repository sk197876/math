(** Federer (1969), 4.5.9, proof of (1), p. 486: "for L^n almost all x"
    the differential Df(x) exists, for a locally Lipschitzian
    f : R^n -> R.  Rademacher's theorem 3.1.6, p. 216, applies to the
    Lipschitzian modifications f~ = f o pi_r (agreeing with f on
    B(0, r)); differentiability is local (3.1.1, p. 209), and
    R^n = U_r U(0, r) with r = 1, 2, 3, .... *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals topology lra.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric LipschitzUP NormDifferentialUP NormSourceChart
  NormDifferentialLocalAgreement MeasureUP MeasureAlmostUP
  MeasureAlmostBasic EuclideanLebesgueDimensions Rademacher
  NormalTopCutoffBound SubgraphLipschitzModification.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphDifferentiableAlmost.
Variable R : realType.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation E1 := (R_n R 1).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation N1 := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hN1 := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
  (real_norm_metric_space hNA) setT f.
Local Notation ft r := (subgraph_lipschitz_modification f r).

(** Source for [subgraph_modification_differentiable_almost]: Federer
    3.1.6, p. 216, applied to f~ = f o pi_r (Lipschitzian), viewed as a
    map into R^1; Federer 4.5.9, proof of (1), p. 486.  Supporting lemma
    (supplied proof detail). *)
Lemma subgraph_modification_differentiable_almost r : 0 < r ->
  measure_almost_everywhere Leb
    [set a | norm_differentiable_at NZ NA setT (ft r) a].
Proof.
move=> hr; have [L [hL hft]] := subgraph_lipschitz_modification_lipschitz
  hLip hr.
pose F := fun x : Z => ([ffun => ft r x] : E1).
have hF : @is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R 1)) setT F.
  exists (L + 1); split; first by rewrite ltr_wpDl.
  split; first by rewrite addr_ge0.
  move=> x y _ _; rewrite !inner_metric_distanceE normal_top_line_norm.
  rewrite /F !ffunE (le_trans (hft x y)) // ler_wpM2r ?inner_norm_nonnegative
    //.
  by rewrite lerDl.
have hBound : norm_bounded_linear N1 NA (@normal_top_line_coordinate R).
  by exists 1; split=> // x; rewrite normal_top_line_norm mul1r.
apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n) _
  (federer_3_1_6 hF)) => a [D hD].
exists (hom_comp (@normal_top_line_coordinate R) D).
have := norm_differential_linear_postcompose hNZ hN1 hNA hD hBound.
suff -> : (fun x => @normal_top_line_coordinate R (F x)) = ft r by [].
by apply: funext => x; rewrite /F /= ffunE.
Qed.

(** Source for [subgraph_differentiable_almost]: "for L^n almost all
    x" Df(x) exists, Federer 4.5.9, proof of (1), p. 486, for locally
    Lipschitzian f (Rademacher 3.1.6, p. 216, on each U(0, r); 3.1.1,
    p. 209, locality of Df).  Supporting lemma (supplied proof
    detail). *)
Lemma subgraph_differentiable_almost :
  measure_almost_everywhere Leb [set a | norm_differentiable_at NZ NA setT f a].
Proof.
have hm := euclidean_lebesgue_is_measure R n.
pose P k := [set a | NZ a < k.+1%:R ->
  norm_differentiable_at NZ NA setT f a].
have hP k : measure_almost_everywhere Leb (P k).
  have hr : 0 < k.+1%:R :> R by rewrite ltr0n.
  apply: (measure_almost_everywhere_mono hm _
    (subgraph_modification_differentiable_almost hr)) => a [D hD] ha.
  exists D; apply: (@norm_differential_local_agreement R Z R^o NZ NA hNZ
    setT setT (ft k.+1%:R) f a D (k.+1%:R - NZ a)) hD.
  - by rewrite subr_gt0.
  - by [].
  - move=> h hh _; rewrite subgraph_lipschitz_modification_agree //.
    apply: (le_trans (real_seminorm_triangle hNZ.1 _ _)); lra.
have := measure_almost_everywhere_countable hm (D := @setT nat) (P := P)
  (countableP _) (fun k _ => hP k).
apply: measure_almost_everywhere_mono => // a ha.
have h0 : 0 <= NZ a by exact: inner_norm_nonnegative.
apply: (ha (Num.bound (NZ a)) Logic.I).
by rewrite (lt_le_trans (archi_boundP h0)) // ler_nat.
Qed.

End SubgraphDifferentiableAlmost.
