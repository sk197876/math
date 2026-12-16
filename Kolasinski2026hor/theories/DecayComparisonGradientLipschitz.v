(** Kolasiński, Lemmas 9.23 and 10.5. Bound the Lipschitz
    constant of the first differential by the second derivative
    bound on the larger comparison ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanHomOperator InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric
  FiniteCoordinates Hom HomInner Bilinear
  HomSpaceTopology HomNormDimensionBound OperatorNorm MetricClosedBalls CoveringFamilyUP InnerClosedBallConvex
  NormRegularity NormDifferentialUP NormDifferentialDirectional NormDifferentialConvexBound
  CurrentMapDifferential RegularityStatement RegularityJetPartials
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne.
From MK2 Require Import DecayComparisonBilinearJet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonGradientLipschitz.
Variables (R : realType) (m k : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E k)).
Local Notation HP := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space (IP m)).
Local Notation U r := (@metric_open_ball R [the metricType R of T] (0%R:T) r).
Local Notation B r := (@metric_closed_ball R [the metricType R of T] (0%R:T) r).
Local Notation Z j := (@ContinuousMultilinear.space R j (E m) (E k) (N m) (N k) (hN m) (hN k)).
Local Notation ZN j := (@ContinuousMultilinear.norm R j (E m) (E k) (N m) (N k) (hN m) (hN k)).
Local Notation hZ j := (@ContinuousMultilinear.laws R j (E m) (E k) (N m) (N k) (hN m) (hN k)).
Variables (u : E m -> E k) (r b M : R).
Local Notation Du := (@current_map_differential R m k (U r) u).
Local Notation D j := (@regularity_jet R m (E k) _ (IP k) (U r) u j).
Local Notation onorm := (@euclidean_operator_norm R m k).

Theorem mk2_9_23_comparison_gradient_lipschitz :
  b < r -> 0 <= M -> norm_class_all_orders (hN m) (hN k) (U r) u ->
  (forall z, B b z -> ZN 2%N (D 2%N z) <= M) ->
  forall x y, B b x -> B b y -> inner_norm HP (Du x-Du y) <= (Num.sqrt m%:R*M)*N m (x-y).
Proof.
move=> br M0 smooth bound x y Bx By.
have inside : B b `<=` U r by move=> z Bz; exact: le_lt_trans Bz br.
have first_actual z : U r z -> has_norm_differential (N m) (N k) (U r) u z (Du z).
  exact: (@current_map_differential_actual R m k (U r) u smooth z).
have [D2 [first [second [_ slots]]]] := @mk2_9_13_comparison_jet_slots R (E m) (E k)
  (N m) (N k) (hN m) (hN k) (U r) u (D 1%N) (D 2%N)
  (fun z hz => @regularity_jet_actual R m (E k) _ (IP k) (U r) u 1%N z (smooth 1%N) hz)
  (fun z hz => @regularity_jet_actual R m (E k) _ (IP k) (U r) u 2%N z (smooth 2%N) hz).
pose P z := continuous_multilinear_one_operator (hZ 1%N) (D 1%N z).
have agree z : U r z -> P z=Du z.
  move=> hz; exact: (@norm_differential_unique R (E m) (E k) (N m) (N k) (hN m) (hN k)
    (U r) u z _ _ (first z hz) (first_actual z hz)).
have point a : N k ((Du x-Du y) a) <= M*N m (x-y)*N m a.
  rewrite (linB (hom_eval_linear a)) -(agree x (inside x Bx)) -(agree y (inside y By)).
  have local := @norm_differential_convex_bound R (E m) (E k) (N m) (N k) (hN m) (hN k)
    (U r) (B b) (fun z => P z a) (M*N m a)
    (@inner_metric_closed_ball_convex R (E m) _ (IP m) 0 b) (mulr_ge0 M0 (inner_norm_nonnegative (IP m) a)).
  have local_bound z : B b z -> exists L : Hom (E m) (E k),
      has_norm_differential (N m) (N k) (U r) (fun w => P w a) z L /\
      forall w, N k (L w) <= M*N m a*N m w.
    move=> Bz; exists (D2 z a); split; first exact: second z a (inside z Bz).
    move=> w; rewrite -mulrA.
    exact: (le_trans (slots z a w (inside z Bz))
      (@ler_wpM2r R _ (mulr_ge0 (inner_norm_nonnegative (IP m) _) (inner_norm_nonnegative (IP m) _)) _ _ (bound z Bz))).
  by have h := local local_bound x y Bx By; rewrite [M*N m a*N m (x-y)]mulrAC in h.
have op_le : onorm (Du x-Du y) <= M*N m (x-y).
  exact: (@hom_operator_norm_least R (E m) (E k) _ _ (IP m) (IP k) m _
    (@coordinate_basisP R m) (Du x-Du y) _ (mulr_ge0 M0 (inner_norm_nonnegative (IP m) _)) point).
have hilbert : inner_norm HP (Du x-Du y) <= Num.sqrt m%:R*onorm (Du x-Du y).
  have same : HP = hom_inner_productP (IP m) (IP k) (@coordinate_basisP R m) by apply: Prop_irrelevance.
  rewrite same -/(hom_norm (IP m) (IP k) (@coordinate_basisP R m) (Du x-Du y)).
  apply: (@hom_norm_le_dimension_operator_norm R (E m) (E k) _ _ (IP m) (IP k) m _
    (@coordinate_basisP R m) (Du x-Du y) (onorm (Du x-Du y))).
  exact: linear_operator_normP.
rewrite -mulrA.
exact: (le_trans hilbert (@ler_wpM2l R (Num.sqrt m%:R) (sqrtr_ge0 _) _ _ op_le)).
Qed.

End DecayComparisonGradientLipschitz.

Section DecayComparisonGradientAtScale.
Variables (R : realType) (m k : nat) (s gamma : R).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation T := (inner_metric_space (IP m)).
Local Notation HP := (@euclidean_hom_inner_productP R m k).
Local Notation r := (4096*s).
Local Notation b := (64*s).
Local Notation U := (@metric_open_ball R [the metricType R of T] (0%R:T) r).
Local Notation B t := (@metric_closed_ball R [the metricType R of T] (0%R:T) t).
Local Notation ZN j := (@ContinuousMultilinear.norm R j (E m) (E k) (N m) (N k) (hN m) (hN k)).
Variable u : E m -> E k.
Local Notation Du := (@current_map_differential R m k U u).
Local Notation D2 := (@regularity_jet R m (E k) _ (IP k) U u 2%N).
Local Notation a := (gamma/Num.sqrt (8 * m%:R)).

Corollary mk2_9_23_larger_solution_gradient_at_scale :
  (0 < m)%N -> 0 < s -> 0 <= gamma <= 1 -> norm_class_all_orders (hN m) (hN k) U u ->
  (forall z, B (256*s) z -> r*ZN 2%N (D2 z) <= a) ->
  exists L : R, 0 <= L /\ b*L <= 1 /\
    forall x y, B b x -> B b y -> inner_norm HP (Du x-Du y) <= L*N m (x-y).
Proof.
move=> dim s0 /andP[gamma0 gamma1] smooth bound.
have m0 : (0:R) < m%:R by rewrite ltr0n.
have denom0 : 0 < Num.sqrt ((8:R) * m%:R) by rewrite sqrtr_gt0 mulr_gt0 ?ltr0n.
have r0 : 0 < r by rewrite mulr_gt0 ?ltr0n.
have b0 : 0 <= b by rewrite mulr_ge0 ?ler0n ?ltW.
have br : b < r by rewrite ltr_pM2r ?ltr_nat.
have M0 : 0 <= a/r := divr_ge0 (divr_ge0 gamma0 (ltW denom0)) (ltW r0).
pose L := Num.sqrt m%:R*(a/r).
exists L; split; first exact: mulr_ge0 (sqrtr_ge0 _) M0.
split.
- have sqrt_dim : Num.sqrt (m%:R:R) <= Num.sqrt (8 * m%:R).
    rewrite ler_sqrt ?mulr_ge0 ?ler0n //.
    by rewrite -[leLHS]mul1r ler_pM2r // ler1n.
  have ratio : Num.sqrt (m%:R:R)/Num.sqrt (8 * m%:R) <= 1 by rewrite ler_pdivrMr ?mul1r.
  have product := ler_pM (divr_ge0 (sqrtr_ge0 _) (ltW denom0)) gamma0 ratio gamma1.
  have value : L = (Num.sqrt m%:R/Num.sqrt (8 * m%:R)*gamma)/r by rewrite /L; ring.
  have r_ne : r != 0 by rewrite gt_eqF.
  rewrite value mulrA -[leRHS](divff r_ne) ler_pM2r ?invr_gt0 //.
  rewrite mulr1 in product.
  apply: le_trans (@ler_wpM2l R b b0 _ _ product) _.
  by rewrite mulr1; exact: ltW br.
apply: (@mk2_9_23_comparison_gradient_lipschitz R m k u r b (a/r) br M0 smooth).
move=> z hz; rewrite ler_pdivlMr // mulrC; apply: bound.
apply: le_trans hz _; by rewrite ler_pM2r // ler_nat.
Qed.

End DecayComparisonGradientAtScale.
