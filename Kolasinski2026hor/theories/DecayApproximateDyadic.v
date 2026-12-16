(** Kolasiński, Lemma 10.7. Apply 10.16(a) to the dyadic sequence
    of the same uncut comparisons used for the height and jet
    estimates. The integrals are translated back to the original
    carrier before applying 10.16(a). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanRectangularAdjoint
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP Hom CoveringFamilyUP MetricClosedBalls MetricSubsetBackground
  HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction MetricDensities
  ContinuousMultilinearSealed NormRegularity NormOpenDomainLaws NormClassHigherRestriction
  NormHigherDifferentialUP NormHigherDifferentialLocal RegularityStatement RegularityJetPartials RegularityJetBounds
  MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition PartialZeroExtension
  SummableRealFunctionUP RealPower PolynomialFunctions PolynomialRepresentations
  NormDifferentialUP MetricSetDistanceUP PositiveRadiusLimits.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import Section8LemmaSetting DecayExcess DecayComparisonGeometryData
  DecayApproximateHeightAtScale DecayApproximateJetRate ComparisonDyadicTranslation
  ComparisonDyadicAtPoint.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayApproximateDyadic.
Variables (R : realType) (m l k : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation H := (@hausdorff_measure R (X n) m).
Local Notation B t := (@metric_closed_ball R (X n) (0:X n) t).
Local Notation domain t := ([set x : X m | N m (x-0) < t]).
Local Notation S t := (@metric_open_ball R (X m) (0:X m) t).
Local Notation Bm t := (@metric_closed_ball R (X m) (0:X m) t).
Local Notation Z h := (@ContinuousMultilinear.space R h (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation ZN h := (@ContinuousMultilinear.norm R h (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation ev h := (@ContinuousMultilinear.evaluation R h (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation laws h := (@ContinuousMultilinear.laws R h (E m) (E l) (N m) (N l) (GN m) (GN l)).
Variables (U : set (X n)) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (A : set (X n)) (a : X n) (u f : R -> X m -> X l) (zeta : R -> R).
Variables (r L C G : R).
Local Notation mu := (local_varifold_weight V).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation graph f := ((fun x : X m => (j x+i (f x) : X n)) @` setT).
Local Notation beta t := (@mk2_9_8_beta R m l U T (0:X n) t V (graph (f t))).
Local Notation jet t h := (@regularity_jet R m (E l) _ (IP l) (domain (32*t)) (u t) h).
Local Notation scale := ((2:R)^+10).
Local Notation s b := (((2:R)^-1)^+b*r).
Local Notation centre := (fun z : X n => (z-a : X n)).
Local Notation A0 := (centre @` A).
Local Notation cut t := (A `&` @metric_closed_ball R (X n) a t).
Local Notation square h := (real_total_integrand (fun z => (h z)^+2)).

Theorem mk2_10_7_dyadic_comparisons (dim : (m <= n)%N) :
  (0 < m)%N -> (0 < k)%N -> open U -> allard_local_varifold V ->
  mk2_8_2_projections T p q -> 0 < r <= 1 -> [ /\ 0 <= L, 0 <= C & 0 <= G ] ->
  measure_measurable H A -> (forall E, (H (A0 `&` E) <= mu E)%E) ->
  (upper_metric_density m (measure_restrict H A) a < +oo)%E ->
  (exists P1, @santilli_3_8_candidate R n m T dim A a 1 0 P1) ->
  (forall t, 0 < t <= r -> B t `<=` U /\ (mu (B t) < +oo)%E /\
    norm_class_all_orders (GN m) (GN l) (domain (32*t)) (u t) /\
    @mk2_9_13_comparison_geometry R m l T p t (u t) (f t) (graph (f t)) /\
    beta t \is a fin_num /\ fine (beta t) <= C*t^+k.+2 /\
    forall x y, N m x < 3*t/2 -> N m y < 3*t/2 -> N l (u t x-u t y) <= L*N m (x-y)) ->
  (forall t, 0 < t <= r -> zeta (scale*t) <= C*real_power (scale*t) (k.+2%:R:R)) ->
  (forall t t' h x, 0 < t <= r -> t <= t' <= 2*t -> (h <= k.+1)%N -> Bm (t/2) x ->
    ZN h (jet t h x-jet t' h x) <= G*real_power t (1-h%:R)*zeta (scale*t)) ->
  forall alpha, 0 < alpha < 1 -> exists F, @santilli_3_8_candidate R n m T dim A a k alpha F.
Proof.
move=> m0 k0 open_U is_V frame /[dup] radius /andP[r0 r1] [L0 C0 G0]
  measurable_A dominated density first data decays diffs alpha alpha_range.
have [measured_shift [mass_shift integral_shift]] := @mk2_10_13_comparison_cut_translation R n m A a.
have measured_A0 := measured_shift measurable_A.
have finite : (H (cut r) < +oo)%E.
  rewrite -mass_shift; apply: le_lt_trans (dominated (B r)) _.
  exact: (data r (andb_true_intro (conj r0 (lexx _)) )).2.1.
have radius_s b : 0 < s b <= r.
  have half_pos : 0 < (2:R)^-1 by rewrite invr_gt0 ltr0n.
  apply/andP; split; first exact: mulr_gt0 (exprn_gt0 b half_pos) r0.
  have half_le : (2:R)^-1 <= 1 by rewrite invf_le1 ?ltr0n // ler1n.
  have power_le : ((2:R)^-1)^+b <= 1 := @exprn_ile1 R b ((2:R)^-1) (ltW half_pos) half_le.
  by rewrite -[leRHS](mul1r r) ler_pM2r.
have next b : 2*s b.+1 = s b.
  have inv_two : (2:R)*(2:R)^-1 = 1 by rewrite mulfV ?pnatr_eq0.
  by rewrite exprS -mulrA (mulrA 2 ((2:R)^-1)) inv_two mul1r.
have ball_norm t x : S t x <-> N m x < t.
  by rewrite /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN.
have interior t x : S t x -> norm_domain_interior (N m) (S t) x.
  move/(ball_norm _ _)=> close_x.
  have eq_ball : S t = domain t.
    apply/seteqP; split=> y.
    - by move/(ball_norm _ _); rewrite /mkset subr0.
    by rewrite /mkset subr0 ball_norm.
  rewrite eq_ball.
  have near : N m (x-0) < t by rewrite subr0.
  exact: (@norm_open_ball_domain_interior R (E m) (N m) (GN m) 0 t x near).
have subset b x : S (2*s b) x -> domain (32*s b) x.
  move/(ball_norm _ _)=> small_x.
  have s0 := (andP (radius_s b)).1.
  have more : 2*s b <= 32*s b by rewrite ler_pM2r ?ler_nat.
  by rewrite /mkset subr0; exact: lt_le_trans small_x more.
pose K := ((1+L)*C)^+2.
pose J := G*C*scale^+k.+2*(2:R)^+k.+1.
pose M := Num.max K J.
have K_M : K <= M by rewrite /M le_max lexx.
have J_M : J <= M by rewrite /M le_max lexx orbT.
have M0 : 0 <= M := le_trans (sqr_ge0 _) K_M.
suff model : exists (P : PolynomialFunction (E m) (E l)) d,
    (polynomial_degree P <= k)%N /\ P 0 = 0 /\ has_norm_differential (N m) (N l) setT P 0 0 /\
    is_metric_set_distance ((fun x : X m => (a+j x+i (P x) : X n)) @` setT) d /\
    (positive_radius_upper_limit (fun t => (t^-(m+2*k.+1))%:E *
      measure_subset_upper_integral H (cut t) (square d)) < +oo)%E /\
    forall alpha, 0 < alpha < 1 -> exists F, @santilli_3_8_candidate R n m T dim A a k alpha F.
  by have [P [d [_ [_ [_ [_ [_ conclusion]]]]]]] := model; exact: conclusion alpha alpha_range.
apply: (@mk2_10_13_comparison_dyadic_at_point R m l k T p q dim A a
  (fun b => u (s b)) r M (fun b h => jet (s b) h)
  m0 k0 radius M0 frame measurable_A finite density first).
- move=> b.
  have /andP[s0 sr] := radius_s b.
  have [inside [mass [_ [geom [fin [cap slope]]]]]] := data (s b) (radius_s b).
  have [w [integral bound]] := @mk2_10_7_actual_comparison_height R m l k U V T p q
    A0 (u (s b)) (f (s b)) (s b) L C open_U is_V frame
    (andb_true_intro (conj s0 (le_trans sr r1))) inside mass L0 C0 measured_A0 dominated geom fin cap slope.
  exists w; split; last exact: le_trans bound (ler_wpM2r (exprn_ge0 _ (ltW s0)) K_M).
  pose err := (fun z : X n => N l (q z-u (s b) (p z))).
  have shifted := (integral_shift (s b) (square err) w%:E).1 integral.
  have agree z y : partial_function_graph (partial_function_precompose centre (square err)) z y <->
      partial_function_graph (square (fun x => err (centre x))) z y.
    change (partial_function_graph (square err) (centre z) y <->
      partial_function_graph (square (fun x => err (centre x))) z y).
    by rewrite !real_total_integrand_graph.
  rewrite /is_measure_subset_integral in shifted *.
  apply: (measure_integral_graph_equivalent _ shifted)=> z y.
  by rewrite !partial_function_zero_extension_graph agree.
- move=> b h _ x near.
  have actual := @regularity_jet_actual R m (E l) _ (IP l) (domain (32*s b)) (u (s b)) h x
    ((data (s b) (radius_s b)).2.2.1 h) (subset b x near).
  exact: ((@norm_higher_differential_open_restriction R (E m) (E l) (N m) (N l) (GN m) (GN l)
    (fun h => Z h) (fun h => ev h) (fun h => ZN h) (fun h => laws h) h
    (domain (32*s b)) (S (2*s b)) (u (s b)) (subset b) (interior (2*s b)) x near _).1 actual).
- move=> b.
  have smooth := (data (s b) (radius_s b)).2.2.1 k.+1.
  have [_ continuous] := @regularity_jet_bound_fields R (E m) (E l) (N m) (N l) (GN m) (GN l)
    (domain (32*s b)) (u (s b)) k.+1 smooth.
  exact: (norm_class_zero_open_restriction (subset b) (interior (2*s b)) (continuous k.+1 (leqnn _))).
move=> b h hk x close_x.
have /andP[t0 _] := radius_s b.+1.
have /andP[s0 sr] := radius_s b.
have below : s b.+1 <= s b.
  rewrite -(next b) -[leLHS](mul1r (s b.+1)); by rewrite ler_pM2r ?ler1n.
have scales : s b.+1 <= s b <= 2*s b.+1 by rewrite below next lexx.
have fraction : s b/4 = s b.+1/2 by rewrite -(next b); field.
have half : Bm (s b.+1/2) x.
  by move: close_x; rewrite fraction /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
have step := @mk2_10_7_adjacent_jet_rate R k h (s b.+1) G C (zeta (scale*s b.+1))
  (ZN h (jet (s b.+1) h x-jet (s b) h x)) t0 (ltac:(by rewrite next; exact: le_trans sr r1)) hk G0 C0
  (diffs (s b.+1) (s b) h x (radius_s b.+1) scales hk half) (decays (s b.+1) (radius_s b.+1)).
rewrite next in step.
exact: le_trans step (ler_wpM2r (exprn_ge0 _ (ltW s0)) J_M).
Qed.

End DecayApproximateDyadic.
