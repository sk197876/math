(** Menne (2010), proof of Lemma 3.11, p. 385. A relatively
    compact open set in the limiting cone union is eventually
    contained in the moving cone unions. Apply the lower bound
    for weak convergence on these opens, then exhaust the union. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom NormMetricScaleContinuity MetricClosedBalls CoveringFamilyUP CompactFiniteCover MeasureUP MeasureBasic
  RadonMeasureUP RadonMeasureBounds ExtendedRealOrderTopology.
From Allard Require Import AllardGrassmann AllardExtendedLimits AllardLocalVarifoldOpenRestriction.
From Menne2010 Require Import MultilayerStatements MultilayerMovingSetInclusion ConeLowerBoundLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerMovingConeMass.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Variable (T : projection_grassmann R n k) (s : R).
Local Notation P := (set_val T : Hom E E).
Local Notation C := (@menne_cone_part R k l T s).
Local Notation U F f t := (\bigcup_(x in F) C x (f x) t).

Lemma menne_3_11_cone_open (x z : X) (t : R) : open (C x z t).
Proof.
have shift : continuous (fun y : X => (y-x : X)).
  apply: (@metric_fixed_lipschitz_continuous R X X _ 1 ler01)=> u v.
  by rewrite !inner_metric_distanceE opprB addrA subrK mul1r.
have -> : C x z t = metric_open_ball z t `&`
    ((fun y : X => (y-x : X)) @^-1` [set w : X | s*N w < N (P w)]) by [].
apply: openI; first exact: metric_open_ball_open.
exact: (continuousP _).1 shift _ (@menne_plane_cone_open R n k T s).
Qed.

Theorem menne_3_11_moving_cone_union_upper (F : set X) (f : X -> X) (t : R)
    (F_ : nat -> set X) (f_ : nat -> X -> X) (t_ b_ : nat -> R) (b : R)
    (mu : set X -> \bar R) (mu_ : nat -> set X -> \bar R) :
  0 <= s -> is_measure mu -> is_radon_measure mu -> (forall j, is_measure (mu_ j)) ->
  (forall A, open A -> (mu A <= limn_einf (fun j => mu_ j A))%E) ->
  (fun j => (t_ j : R^o)) @ \oo --> (t:R^o) ->
  (fun j => (b_ j : R^o)) @ \oo --> (b:R^o) ->
  (forall e, 0 < e -> \forall j \near \oo,
    forall x, F x -> exists y, F_ j y /\ mdist x y <= e /\ mdist (f x) (f_ j y) <= e) ->
  (\forall j \near \oo, (mu_ j (U (F_ j) (f_ j) (t_ j)) <= (b_ j)%:E)%E) ->
  (mu (U F f t) <= b%:E)%E.
Proof.
move=> s0 measure_mu radon_mu measure_mu_ weak_lower radii bounds approach upper.
pose W := U F f t.
have open_W : open W by apply: bigcup_open=> x _; exact: menne_3_11_cone_open.
have [K [O [compact_K open_O increasing cover]]] := @open_set_compact_exhaustion R n W open_W.
have upper_open i : (mu (O i) <= b%:E)%E.
  rewrite leNgt; apply/negP=> above.
  have [q [below above_q]] := @extended_rationals_order_dense R _ _ above.
  have eventual_low := limn_einf_gt (lt_le_trans above_q (weak_lower (O i) (open_O i).1)).
  have below_R : b < (ratr q : R) by move: below; rewrite lte_fin.
  have eventual_high := real_cvg_eventually_lt bounds below_R.
  have [e [e0 contain]] := @menne_3_11_compact_moving_cone_containment R k l T s t F (K i) f
    s0 (compact_K i).1 (compact_K i).2.
  have eventual_radius : \forall j \near \oo, t-e < t_ j.
    by apply: real_cvg_eventually_gt radii _; lra.
  have eventual_contained : \forall j \near \oo, K i `<=` U (F_ j) (f_ j) (t_ j).
    apply: (filterS2 _ _ eventual_radius (approach e e0))=> j radius estimates.
    apply: (contain (F_ j) (f_ j) (t_ j) _ estimates).
    by lra.
  have F_nat := @filter_filter nat \oo eventually_filter.
  have [j [[included mass] [large small]]] := filter_ex (@filterI nat \oo F_nat _ _
    (@filterI nat \oo F_nat _ _ eventual_contained upper)
    (@filterI nat \oo F_nat _ _ eventual_low eventual_high)).
  have mass_O := le_trans (measure_mono (measure_mu_ j) (subset_trans (open_O i).2 included)) mass.
  have strict_upper : ((b_ j)%:E < (ratr q : R)%:E)%E by rewrite lte_fin.
  by move: (lt_trans (lt_le_trans large mass_O) strict_upper); rewrite ltxx.
apply: (@radon_inner_least R X mu radon_mu W open_W)=> A compact_A in_W.
have [D _ cover_D] := @compact_open_finite_cover X _ ([set: nat]) O A compact_A
  (fun i _ => (open_O i).1) (subset_trans in_W cover).
pose i := \max_(v <- D) v.
have in_O : A `<=` O i.
  move=> x Ax; have [j Dj Oj] := cover_D x Ax.
  have ji : (j <= i)%N by apply: leq_bigmax_seq.
  exact: increasing j i ji x Oj.
exact: le_trans (measure_mono measure_mu in_O) (upper_open i).
Qed.

End MultilayerMovingConeMass.
