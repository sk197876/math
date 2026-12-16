(** Kolasiński, Lemma 10.16(a). The integral alternative implies
    the successive-differential estimates on the quarter balls.
    Apply the already proved differential form with an enlarged
    common bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanRectangularAdjoint
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP ContinuousMultilinearSealed ContinuousMultilinearNorm
  NormClassOneUP NormDifferentialUP NormHigherDifferentialUP CoveringFamilyUP MetricClosedBalls MetricSetDistanceUP
  MetricDensities HausdorffMeasure HausdorffClosedCoverAgreement MeasureUP MeasureBasic MeasureRestriction
  MeasureFiniteClosure BorelRegularMeasureUP TopologicalBorel MeasureSubsetIntegral MeasureIntegralUniqueness MeasureIntegralBounds
  MeasureIntegralGraphEquivalence PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition PartialZeroExtension
  ExtendedRealOrderTopology PositiveRadiusLimits PositiveRadiusLimitBounds SummableRealFunctionUP PolynomialFunctions PolynomialRepresentations.
From Allard Require Import AllardGrassmann.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From Federer Require Import EuclideanLebesgueDimensions NormOpenDomainLaws NormHigherDifferentialLocal.
From MK2 Require Import Section8LemmaSetting ComparisonDyadicAtPoint
  ComparisonTaylorIntegralDecay ComparisonDyadicDifferentialRescale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicIntegralAtPoint.
Variables (R : realType) (m l k : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation H := (@hausdorff_measure R (X n) m).
Local Notation Z j := (@ContinuousMultilinear.space R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ZN j := (@ContinuousMultilinear.norm R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation hZ j := (@ContinuousMultilinear.laws R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis dim : (m <= n)%N.
Variables (A : set (X n)) (a : X n) (v : nat -> E m -> E l) (r M : R).
Variable D : nat -> forall j, E m -> Z j.
Local Notation s b := (((2:R)^-1)^+b*r).
Local Notation U b := (@metric_open_ball R (X m) (0:X m) (2*s b)).
Local Notation cut t := (A `&` @metric_closed_ball R (X n) a t).
Local Notation centre := (fun z : X n => (z-a : X n)).
Local Notation err g := (fun z : X n => N l (q z-g (p z))).
Local Notation exponent := (m+2*k.+1)%N.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation graph P := ((fun x : X m => (a+j x+i (P x) : X n)) @` setT).
Local Notation square h := (real_total_integrand (fun z => (h z)^+2)).

Local Notation half_ball := (@metric_open_ball R (X m) (0:X m) (1/2)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation top := ((m+k.+1+k).+1)%N.
Local Notation scaled_map b x := ((s b)^-1 *: (v b.+1 (s b*:x)-v b (s b*:x))).
Variable Dw : nat -> forall j, E m -> Z j.

Theorem mk2_10_16_a_of_integral_bounds :
  (0 < m)%N -> (0 < k)%N -> 0 < r <= 1 -> 0 <= M -> mk2_8_2_projections T p q ->
  measure_measurable H A -> (H (cut r) < +oo)%E ->
  (upper_metric_density m (measure_restrict H A) a < +oo)%E ->
  (exists P1, @santilli_3_8_candidate R n m T dim A a 1 0 P1) ->
  (forall b, exists w : R,
    is_measure_subset_integral H (cut (s b)) (square (fun z => err (v b) (centre z))) w%:E /\ w <= M*(s b)^+exponent) ->
  (forall b j, (j <= k.+1)%N -> forall x, U b x ->
    has_norm_higher_differential (N m) (fun d => ev d) (fun d => ZN d) (U b) (v b) j x (D b j x)) ->
  (forall b, norm_class_zero (N m) (ZN k.+1) (U b) (D b k.+1)) ->
  (forall b j, (j <= top)%N -> forall x, half_ball x ->
    has_norm_higher_differential (N m) (fun d => ev d) (fun d => ZN d)
      half_ball (fun y => scaled_map b y) j x (Dw b j x)) ->
  (forall b, norm_class_zero (N m) (ZN top) half_ball (Dw b top)) ->
  (forall b, exists L : R,
    is_measure_subset_integral Leb half_ball (real_total_integrand (fun x => N l (scaled_map b x))) L%:E /\
    L <= M*(s b)^+(2*k.+1)) ->
  (forall b x, half_ball x -> ZN top (Dw b top x) <= M) ->
  exists (P : PolynomialFunction (E m) (E l)) (distance : X n -> R),
    (polynomial_degree P <= k)%N /\ P 0 = 0 /\ has_norm_differential (N m) (N l) setT P 0 0 /\
    is_metric_set_distance (graph P) distance /\
    (positive_radius_upper_limit (fun rho : R => (rho^-exponent)%:E *
      measure_subset_upper_integral H (cut rho) (square distance)) < +oo)%E /\
    forall alpha, 0 < alpha < 1 -> exists F, @santilli_3_8_candidate R n m T dim A a k alpha F.
Proof.
move=> m0 k0 /[dup] radius /andP[r0 r1] M0 frame measured_A finite_A density first
  height smooth continuous_top regular_W continuous_W integrals bound_W.
have [C [C0 bound]] := @mk2_10_16_taylor_integral_decay R m l k.
pose enlargement := (1+C)*M.
have enlarge : M <= enlargement.
  by rewrite /enlargement mulrDl mul1r lerDl mulr_ge0.
have enlargement0 := le_trans M0 enlarge.
have radius_s b : 0 < s b <= 1.
  have half_pos : 0 < (2:R)^-1 by rewrite invr_gt0 ltr0n.
  apply/andP; split; first exact: mulr_gt0 (exprn_gt0 b half_pos) r0.
  have half_le : (2:R)^-1 <= 1 by rewrite invf_le1 ?ltr0n // ler1n.
  have power_le : ((2:R)^-1)^+b <= 1 := @exprn_ile1 R b ((2:R)^-1) (ltW half_pos) half_le.
  by have h := ler_pM (exprn_ge0 b (ltW half_pos)) (ltW r0) power_le r1; rewrite mul1r in h.
have next b : 2*s b.+1 = s b.
  have inv_two : (2:R)*(2:R)^-1 = 1 by rewrite mulfV ?pnatr_eq0.
  by rewrite exprS -mulrA (mulrA 2 ((2:R)^-1)) inv_two mul1r.
have ball_norm t x : @metric_open_ball R (X m) 0 t x <-> N m x < t.
  by rewrite /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN.
have interior t x : @metric_open_ball R (X m) 0 t x -> norm_domain_interior (N m) (@metric_open_ball R (X m) 0 t) x.
  move/(ball_norm _ _)=> close_x.
  have eq_ball : @metric_open_ball R (X m) 0 t = [set z : X m | N m (z-0) < t].
    apply/seteqP; split=> z.
    - by change (@metric_open_ball R (X m) 0 t z -> N m (z-0) < t); rewrite subr0 ball_norm.
    by change (N m (z-0) < t -> @metric_open_ball R (X m) 0 t z); rewrite subr0 ball_norm.
  have near : N m (x-0) < t by rewrite subr0.
  rewrite eq_ball.
  exact (@norm_open_ball_domain_interior R (E m) (N m) (hN m) 0 t x near).
apply: (@mk2_10_13_comparison_dyadic_at_point R m l k T p q dim A a v r enlargement D
  m0 k0 radius enlargement0 frame measured_A finite_A density first _ smooth continuous_top).
- move=> b; have [w0 [integral upper]] := height b.
  exists w0; split; first exact integral.
  exact: (le_trans upper (@ler_wpM2r R _ (exprn_ge0 _ (ltW (andP (radius_s b)).1)) _ _ enlarge)).
move=> b j hj x close_x.
have s0 := (andP (radius_s b)).1.
have ir0 : 0 < (s b)^-1 by rewrite invr_gt0.
have restore : s b*:((s b)^-1*:x) = x by rewrite scalerA mulfV ?gt_eqF // scale1r.
have scaled_close : N m ((s b)^-1*:x) <= 1/4.
  rewrite (real_seminorm_scale (hN m).1) (gtr0_norm ir0).
  have h := @ler_wpM2l R (s b)^-1 (ltW ir0) _ _ close_x.
  by rewrite mulrA mulVf ?gt_eqF // mul1r in h.
have in_half : half_ball ((s b)^-1*:x).
  apply/(ball_norm _ _); apply: le_lt_trans scaled_close _.
  by lra.
have scaled_in y : half_ball y -> U b.+1 (s b*:y).
  move/(ball_norm _ _)=> Hy; apply/(ball_norm _ _).
  rewrite next (real_seminorm_scale (hN m).1) (gtr0_norm s0) -[ltRHS]mulr1.
  by rewrite ltr_pM2l //; apply: lt_trans Hy _; rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have subset y : U b.+1 y -> U b y.
  move/(ball_norm _ _); rewrite next=> hy; apply/(ball_norm _ _).
  apply: lt_le_trans hy _; by rewrite -[leLHS]mul1r ler_pM2r // ler1n.
have old y : U b.+1 y -> has_norm_higher_differential (N m) (fun d => ev d) (fun d => ZN d)
    (U b.+1) (v b) j y (D b j y).
  move=> hy; apply: (@norm_higher_differential_open_restriction R (E m) (E l) (N m) (N l) (hN m) (hN l)
    (fun j => Z j) (fun j => ev j) (fun j => ZN j) (fun j => hZ j) j (U b) (U b.+1) (v b)
    subset (interior (2*s b.+1)) y hy _).1.
  exact: (smooth b j hj y (subset y hy)).
have top_order : (k.+1 <= top)%N by rewrite -addnS; exact: leq_addl.
have exact_scale := @mk2_10_16_dyadic_differential_rescale R (E m) (E l) (N m) (N l) (hN m) (hN l)
  (fun j => Z j) (fun j => ev j) (fun j => ZN j) (fun j => hZ j)
  (U b.+1) half_ball (s b) (v b) (v b.+1) j (D b j) (D b.+1 j) (Dw b j)
  s0 (interior (2*s b.+1)) (interior (1/2)) scaled_in old (smooth b.+1 j hj)
  (regular_W b j (leq_trans hj top_order)) _ in_half.
rewrite restore in exact_scale.
have [L [integral upper]] := integrals b.
have point := bound (fun y => scaled_map b y) (Dw b) L M (s b) _ j (radius_s b) scaled_close M0 hj
  integral upper (bound_W b) (regular_W b) (continuous_W b).
rewrite exact_scale.
have h := @ler_wpM2l R (s b) (ltW s0) _ _ point.
have same : s b*(C*M*(s b)^+k.+1) = C*M*(s b)^+k.+2 by rewrite (exprS (s b) k.+1); ring.
rewrite same in h.
apply: le_trans h _.
apply: (@ler_wpM2r R _ (exprn_ge0 _ (ltW s0))).
by rewrite /enlargement mulrDl mul1r lerDr.
Qed.

End ComparisonDyadicIntegralAtPoint.
