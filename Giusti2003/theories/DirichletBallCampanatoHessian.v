(** Giusti (2003), section 10.3. Apply the interior Campanato
    iteration and the uniformly rotated boundary estimate to the
    weak Hessian of the same solution on the whole ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanOrthogonalAdjointInverse EuclideanRectangularAdjoint OrthogonalMaps
  EuclideanCoordinateSplit FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP CurrentMapDifferential
  EllipticSystemForms SymmetricForms SymmetricOperatorNorm EuclideanRankOneInner
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP ExtendedRealOrderLimit RadialHolderExtensionPolar
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BallBoundaryCharts BoundaryFlatteningForms
  BoundarySquareRestriction BoundaryQuotientComponentBound BoundaryNormalSecondEstimate.
From Giusti2003 Require Import BoundaryBallPhysicalHessian BoundaryHessianFullMoment
  BoundaryRotatedPoleGeometry BoundaryOrthogonalPatchGeometry
  BoundaryOrthogonalBallImage BoundaryOrthogonalForm BoundaryOrthogonalMoments
  BoundaryOrthogonalVolumeEquation BoundaryOrthogonalApproximation.
From Giusti2003 Require Import BoundaryBallRestrictedMass BoundaryOrthogonalPhysicalGradient.
From mathcomp Require Import cardinality.
From Federer Require Import EllipticInnerTwoForm ClassOneWeakHarmonic CoveringFamilyUP MetricClosedBalls MeasureFiniteClosure FiniteBorelProductRestriction
  RealPower RestrictedAlmostEverywhere MeasureIntegralAlmostEquality MeasureIntegralGraphEquivalence
  MeasureAlmostUP MeasureAlmostBasic RealPowerNaturalHausdorff.
From GT2001 Require Import MollificationLpRestriction.
From Giusti2003 Require Import BallBoundaryCharts BoundaryWeakDerivativeRestriction
  BoundaryLocalWeakDerivativeUnique.
From Federer Require Import EuclideanBallVolume EllipticInwardBalls EllipticFiniteTestIntegrals RestrictedFunctionMeasurability.
From Giusti2003 Require Import InteriorVolumeHessianEndpoint InteriorHessianMomentRestriction
  BoundaryHessianColumnAssembly BoundaryVolumeEquationRestriction BoundaryBoundedVolumeMoments
  DirichletGradientAssembly DirichletConstantFormIntegral InteriorHomogeneousComparison.
From Giusti2003 Require Import BoundaryBallCampanatoGluing BoundaryLaplaceCapMoments.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletBallCampanatoHessian.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation dotX := (@euclidean_inner_product R m).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation e := (@coordinate_basis R m).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation ball := [set x : E | `|x| < r].
Local Notation mu Q := (measure_restrict Leb Q).
Local Notation hm Q := (measure_restrict_is_measure hLeb Q).
Local Notation nu := (mu ball).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma T f := (is_measure_measurable_function gamma (partial_function_total (f : E -> T))).
Local Notation L gamma := (total_scalar_lp gamma (2:R)%:E).
Local Notation N gamma := (finite_total_scalar_lp_norm gamma (2:R)%:E).
Local Notation SqH F := (fun x => (NH (F x))^+2).
Local Notation SqY F := (fun x => (NY (F x))^+2).
Local Notation d S f := (@current_map_differential R m k S f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z)).
Local Notation ob := (@metric_open_ball R E).
Local Notation cap p s := (ob p s `&` ob (0:E) r).
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation p0 := (chart (0:X)).
Local Notation J := [the finType of ('I_m * 'I_m * 'I_k)%type].
Local Notation J0 := [the finType of ('I_m * 'I_m)%type].
Local Notation S W W0 := (fun x => \sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x-W0 i l j)^+2).
Variable hB : forall x, ball x -> norm_domain_interior NX ball x.

Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation col W := (fun i x => build (fun l j => W l i j x)).
Local Notation center W := (fun i => build (fun l j => W l i j)).
Local Notation square W := (fun x => \sum_(i < m) (NH (W i x))^+2).
Local Notation shift W L := (fun i x => W i x-L i).
Local Notation rate s := (real_power s m%:R).
Local Notation Z := (fun (_ _ : 'I_m) (_ : 'I_k) => (0:R)).

Local Lemma giusti_10_13_hessian_coordinate_shift
    (W : 'I_m -> 'I_m -> 'I_k -> X -> R) (L : 'I_m -> 'I_m -> 'I_k -> R) :
  square (shift (col W) (center L))=S W L.
Proof.
apply: funext=> x.
rewrite exchange_big.
apply: eq_bigr=> i _; rewrite elliptic_hom_norm_square.
apply: eq_bigr=> l _; apply: eq_bigr=> j _.
by rewrite giusti_10_32_hom_difference_entry !giusti_10_61_assembled_gradientE.
Qed.

Theorem giusti_10_13_actual_ball_hessian_campanato :
  exists C, 0 <= C /\
    forall (u g : X -> Y) (F : X -> H) (theta : nat -> X -> Y)
      (W : 'I_m -> 'I_m -> 'I_k -> X -> R) a b g0 (a_j b_j : nat -> R) vmax w E0,
      M nu YT u -> I nu (SqY u) a -> M nu HT F -> I nu (SqH F) b ->
      M nu YT g -> I nu (SqY g) g0 -> 0 <= vmax -> (forall x, NY (g x) <= vmax) ->
      (forall phi, is_elliptic_system_test ball phi -> exists s : R,
        I nu (fun x => dotH (F x) (d ball phi x)) s /\ I nu (fun x => dotY (g x) (phi x)) s) ->
      (forall j, is_elliptic_system_test ball (theta j)) ->
      (forall j, M nu YT (fun x => theta j x-u x) /\ I nu (SqY (fun x => theta j x-u x)) (a_j j)) ->
      (forall j, M nu HT (fun x => d ball (theta j) x-F x) /\ I nu (SqH (fun x => d ball (theta j) x-F x)) (b_j j)) ->
      Lim a_j -> Lim b_j ->
      (forall i j, @has_weak_derivative R m ball hB 1%N
        (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (e i) j)) ->
      (forall i l j, L nu (W i l j) /\ @has_weak_derivative R m ball hB 1%N
        (gt_one_coordinate_multiindex i) (fun x => F x (e l) j) (W i l j)) ->
      I nu (S W Z) w -> 0 <= E0 -> w <= E0 ->
      2*(a+b+g0)+vmax^+2 <= E0 -> vmax^+2*euclidean_unit_ball_volume R m <= E0 ->
      forall z s, metric_closed_ball (0:E) r z -> 0 < s ->
        exists L q, I (mu (ob (0:E) r `&` ob z s)) (square (shift (col W) L)) q /\ q <= C*E0*s^+m.
Proof.
have [rho [Cb [hRho [hCb hBoundary]]]] := @giusti_10_13_laplace_boundary_cap_moments R n k r hr hB.
have [A [hA hOp]] := @elliptic_inner_two_form_exists R H dotH hH.
have hRank v w : 1*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w).
  rewrite mul1r hA (@euclidean_rank_one_inner_pairing R m k v w w).
  by rewrite (inner_norm_sqr hX v) (inner_norm_sqr hY w).
have [Ci [hCi hInt]] := @giusti_10_39_interior_volume_hessian_endpoint R n k A 1 1 ltr01 ler01 hOp hRank.
have [C [hC hGlue]] := @giusti_10_13_ball_campanato_gluing R n k r hr rho Cb Ci hRho hCb hCi.
exists C; split=> //.
move=> u g F theta W a b g0 a_j b_j vmax w E0 hu ha hF hb hg hg0 hVmax hLoad hWeak hSmooth
  hAE hDE hLA hLB hWD hW hw hE0 hEw hEb hEg.
have eBall : ball = ob (0:E) r.
  apply/seteqP; split=> x; by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0 inner_norm_topologyE.
have eW : (fun x => \sum_(i < m) \sum_(l < m) \sum_(j < k) (W l i j x)^+2) = S W Z.
  apply: funext=> x; rewrite exchange_big.
  by apply: eq_bigr=> i _; apply: eq_bigr=> l _; apply: eq_bigr=> j _; rewrite subr0.
have hTran := @giusti_10_38_assembled_hessian_moments R E m k nu (hm ball) (fun i l => W l i) w.
rewrite eW in hTran.
have [wb [hws hWB]] := hTran (fun i l j => (hW l i j).1) hw.
have hI : I nu (square (col W)) w.
  have h := @elliptic_finite_test_integrals_sum R E nu (hm ball) 'I_m
    (fun i x => (NH (col W i x))^+2) wb (fun i => (hws i).2).
  by rewrite hWB in h.
have hCaps p s (hp : NX p=r) (hs : 0 < s) (hS : s <= rho) :
    exists L q, I (mu (ob (0:E) r `&` ob p s)) (square (shift (col W) L)) q /\ q <= Cb*E0*s^+m.
  have [L [q [hq hQ]]] := @hBoundary u g F theta W a b g0 a_j b_j vmax
    hu ha hF hb hg hg0 hVmax hLoad hWeak hSmooth hAE hDE hLA hLB
    (fun i l j => (hW i l j).2) p s hp hs hS.
  exists (center L),q; split.
  - rewrite giusti_10_13_hessian_coordinate_shift setIC.
    exact: hq.
  have h := @ler_wpM2r R _ (exprn_ge0 m (ltW hs)) _ _ (@ler_wpM2l R _ hCb _ _ hEb).
  exact: le_trans hQ h.
have hEquation phi (hPhi : is_elliptic_system_test ball phi) : exists z,
    I nu (fun x => elliptic_form_value A (F x) (d ball phi x)) z /\ I nu (fun x => dotY (g x) (phi x)) z.
  have [z [hz hzg]] := hWeak phi hPhi.
  exists z; split; last exact hzg.
  have eA : (fun x => elliptic_form_value A (F x) (d ball phi x)) =
      (fun x => dotH (F x) (d ball phi x)).
    by apply: funext=> x; rewrite hA.
  by rewrite eA.
have hInside z outer B (hOuter : 0 < outer) (hSub0 : ob z outer `<=` ob (0:E) r) (hB0 : 0 <= B) :
    (exists L q, I (mu (ob z outer)) (square (shift (col W) L)) q /\ q <= B*outer^+m) ->
    forall t, 0 < t -> t <= outer ->
      exists L q, I (mu (ob z t)) (square (shift (col W) L)) q /\ q <= Ci*(B+E0)*t^+m.
  move=> [L0 [q0 [hq0 hQ0]]] t ht hT.
  have hData s (hs : 0 < s) (hS : s <= outer) :
      exists a0 b0 g1 b1,
        (M (mu (ob z s)) YT u /\ I (mu (ob z s)) (SqY u) a0) /\
        (M (mu (ob z s)) HT F /\ I (mu (ob z s)) (SqH F) b0) /\
        (M (mu (ob z s)) YT g /\ I (mu (ob z s)) (SqY g) g1) /\ g1 <= E0*rate s /\
        (forall i j, @has_weak_derivative R m (ob z s) (@elliptic_euclidean_ball_interior R m z s) 1%N
          (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (e i) j)) /\
        (forall i l j, @has_weak_derivative R m (ob z s) (@elliptic_euclidean_ball_interior R m z s) 1%N
          (gt_one_coordinate_multiindex i) (fun x => F x (e l) j) (W i l j)) /\
        (forall phi, is_elliptic_system_test (ob z s) phi -> exists v : R,
          I (mu (ob z s)) (fun x => elliptic_form_value A (F x) (d (ob z s) phi x)) v /\
          I (mu (ob z s)) (fun x => dotY (g x) (phi x)) v) /\
        (forall i, M (mu (ob z s)) HT (col W i)) /\ I (mu (ob z s)) (square (col W)) b1.
    pose U := ob z s.
    have hSub : U `<=` ball.
      rewrite eBall.
      by move=> x hx; apply: hSub0; exact: lt_le_trans hx hS.
    have hUM := @elliptic_open_ball_measurable R m z s.
    pose hUI := @elliptic_euclidean_ball_interior R m z s.
    have [huS [a0 [haS _]]] := @giusti_10_3_square_moment_restrict R E Y dotY hY Leb hLeb ball U hSub hUM u a hu ha.
    have [hFS [b0 [hbS _]]] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb ball U hSub hUM F b hF hb.
    have hgS : M (mu U) YT g.
      rewrite -(@measure_restrict_nested_subset R E Leb ball U hSub).
      exact: (@measurable_function_for_restricted_measure R E YT nu (hm ball) U _ hg).
    have hMass : mu U setT = (euclidean_unit_ball_volume R m*s^+m)%:E.
      by rewrite /measure_restrict setIT; exact: elliptic_open_ball_measure hs.
    have hGae : measure_almost_everywhere (mu U) [set x : E | NY (g x) <= vmax].
      apply: (@measure_almost_everywhere_mono R E (mu U) (hm U) setT _ _ (measure_almost_everywhere_true (hm U))).
      by move=> x _; exact: hLoad.
    have [g1 [hgI /andP[_ hgD]]] := @giusti_10_63_bounded_volume_square_moment R E Y dotY hY
      (mu U) (hm U) _ vmax g hVmax hMass hgS hGae.
    have hgB : g1 <= E0*rate s.
      rewrite (@real_power_natural_exponent R s m (ltW hs)).
      apply: le_trans hgD _; rewrite mulrA.
      exact: (@ler_wpM2r R _ (exprn_ge0 _ (ltW hs)) _ _ hEg).
    have hG i : M (mu U) HT (col W i).
      rewrite -(@measure_restrict_nested_subset R E Leb ball U hSub).
      exact: (@measurable_function_for_restricted_measure R E HT nu (hm ball) U _ (hws i).1).
    have [q [_ [hq _]]] := @giusti_10_38_hessian_moment_restrict R E m k Leb hLeb ball U hSub hUM
      (col W) w (fun i => (hws i).1) hI.
    exists a0,b0,g1,(\sum_i q i); split; first exact (conj huS haS).
    split; first exact (conj hFS hbS).
    split; first exact (conj hgS hgI).
    split=> //; split.
    - move=> i j.
      exact (@giusti_10_3_weak_derivative_restrict R m U ball hUI hB hSub 1%N
        (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (e i) j) (hWD i j)).
    split.
    - move=> i l j.
      exact (@giusti_10_3_weak_derivative_restrict R m U ball hUI hB hSub 1%N
        (gt_one_coordinate_multiindex i) (fun x => F x (e l) j) (W i l j) (hW i l j).2).
    split.
    - exact: (@giusti_10_3_weak_volume_equation_restrict R m k ball U hB hSub hUM (fun _ => A) F g hEquation).
    by split.
  have hQ' : q0 <= B*rate outer by rewrite (@real_power_natural_exponent R outer m (ltW hOuter)).
  have [L [q [hq hQ]]] := @hInt z outer hOuter u g F W B E0 hB0 hE0 hData (ex_intro _ L0 (ex_intro _ q0 (conj hq0 hQ'))) t ht hT.
  exists L,q; split; first exact hq.
  by move: hQ; rewrite (@real_power_natural_exponent R t m (ltW ht)).
apply: (@hGlue (col W) E0 w hE0 _ _ hEw hCaps hInside).
- by rewrite -eBall; move=> i; exact: (hws i).1.
by rewrite -eBall.
Qed.
End DirichletBallCampanatoHessian.
