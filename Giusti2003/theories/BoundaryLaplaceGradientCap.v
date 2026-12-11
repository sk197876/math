(** Giusti (2003), section 10.3, the regular boundary argument
    for Theorem 10.15. Rotate an arbitrary boundary cap to the
    pole and carry the gradient oscillation back to the ball. *)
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
From Federer Require Import EllipticInnerTwoForm ClassOneWeakHarmonic CoveringFamilyUP MeasureFiniteClosure FiniteBorelProductRestriction
  RestrictedAlmostEverywhere MeasureIntegralAlmostEquality MeasureIntegralGraphEquivalence
  MeasureAlmostUP MeasureAlmostBasic RealPowerNaturalHausdorff.
From GT2001 Require Import MollificationLpRestriction.
From Giusti2003 Require Import BallBoundaryCharts BoundaryWeakDerivativeRestriction
  BoundaryLocalWeakDerivativeUnique.
From Giusti2003 Require Import BoundaryPoleCubeGeometry BoundaryPoleHessianEndpoint
  BoundaryOrthogonalLaplaceForm BoundaryOrthogonalHessianFormula BoundaryOrthogonalHessianMoment.
From Federer Require Import RegularityVectorWeakLimit.
From Giusti2003 Require Import BoundaryOrthogonalPatchIntegral BoundaryOrthogonalForm.
From Giusti2003 Require Import BoundaryPoleGradientEndpoint BoundaryOrthogonalDivergenceEquation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryLaplaceGradientCap.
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
Local Notation MY f a := (M nu YT f /\ I nu (SqY f) a).
Local Notation MH f a := (M nu HT f /\ I nu (SqH f) a).

Theorem giusti_10_57_laplace_boundary_gradient_cap :
  exists rho C, 0 < rho /\ 0 <= C /\
    forall (u : X -> Y) (F f : X -> H) (theta : nat -> X -> Y)
      a b f0 (a_j b_j : nat -> R) vmax,
      MY u a -> MH F b -> MH f f0 -> 0 <= vmax -> (forall x, NH (f x) <= vmax) ->
      (forall phi, is_elliptic_system_test ball phi -> exists s : R,
        I nu (fun x => dotH (F x) (d ball phi x)) s /\
        I nu (fun x => dotH (f x) (d ball phi x)) s) ->
      (forall j, is_elliptic_system_test ball (theta j)) ->
      (forall j, MY (fun x => theta j x-u x) (a_j j)) ->
      (forall j, MH (fun x => d ball (theta j) x-F x) (b_j j)) ->
      Lim a_j -> Lim b_j ->
      forall p s, NX p=r -> 0 < s -> s <= rho ->
        exists L q, I (mu (cap p s)) (SqH (fun x => F x-L)) q /\ q <= C*(a+b+vmax^+2)*s^+m.
Proof.
have [A [hA hOp]] := @elliptic_inner_two_form_exists R H dotH hH.
have hRank v w : 1*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w).
  rewrite mul1r hA (@euclidean_rank_one_inner_pairing R m k v w w).
  by rewrite (inner_norm_sqr hX v) (inner_norm_sqr hY w).
have [rho [C [hRho [hC hPole]]]] :=
  @giusti_10_57_pole_physical_gradient_endpoint R n k r hr A 1 1 ler01 hOp ltr01 hRank hA.
exists rho,C; split=> //; split=> //.
move=> u F f theta a b f0 a_j b_j vmax hu hF hf hVmax hLoad hWeak hSmooth hAE hDE hLA hLB p s hp hs hS.
have eBall : ball = ob (0:E) r.
  apply/seteqP; split=> x; by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0 inner_norm_topologyE.
have [q [hq [hqp _]]] := @giusti_10_3_rotated_pole_neighbourhood R n r hr p hp.
pose Q := hom_of_linear q.
have hQ : is_orthogonal_map dotX dotX (hom_as_linear Q) := hq.
pose inv := euclidean_rectangular_adjoint Q.
have hInv := @euclidean_orthogonal_adjoint_orthogonal R m Q hQ.
have ePole : p0 = euclidean_join (0,r).
  have e0 : chart (euclidean_join (0,r)) = 0.
    rewrite giusti_8_5_ball_boundary_chart_join /giusti_8_5_spherical_graph normr0 expr0n // subr0.
    by rewrite sqrtr_sqr (ger0_norm (ltW hr)) subrr /euclidean_join /= !linear0 addr0.
  by rewrite -e0 giusti_8_5_ball_boundary_chart_involutive.
have hQP : Q p=p0 by rewrite ePole; exact: hqp.
have hQN x : NX (Q x)=NX x := @orthogonal_map_norm R X X dotX dotX hX hX (hom_as_linear Q) hQ x.
have hPull t : (hom_as_linear Q : E -> E) @^-1` (cap p0 t) = cap p t.
  have hD (x y : E) : mdist (Q x : E) (Q y : E)=mdist x y.
    by rewrite !inner_metric_distanceE -(linearB (hom_as_linear Q)) hQN.
  have hZ : Q (0:X) = 0 := linear0 (hom_as_linear Q).
  have ep (x : E) : mdist (p0:E) (Q x:E) = mdist (p:E) x.
    by rewrite -hQP hD.
  have ez (x : E) : mdist (0:E) (Q x:E) = mdist (0:E) x.
    transitivity (mdist (Q (0:X):E) (Q x:E)); first by rewrite hZ.
    exact: hD.
  have e (x : E) : cap p0 t (Q x) <-> cap p t x.
    by rewrite /metric_open_ball /= ep ez.
  by apply/seteqP; split=> x; [exact: (e x).1 | exact: (e x).2].
have hMeas y t : measure_measurable Leb (cap y t) := @measure_measurable_intersection R E Leb hLeb _ _
  (@elliptic_open_ball_measurable R m y t) (@elliptic_open_ball_measurable R m (0:E) r).
have hGeo t := @giusti_10_3_orthogonal_preimage_patch R m Q hQ (cap p0 t)
  (@giusti_10_13_pole_ball_interiors R n r t) (hMeas p0 t).
pose u_Q x := u (inv x).
pose theta_Q (k0 : nat) x := theta k0 (inv x).
have eB := @giusti_10_3_orthogonal_ball_image R m inv hInv r.
have hMY v z : M nu YT v -> I nu (SqY v) z -> M nu YT (fun x => v (inv x)) /\ I nu (SqY (fun x => v (inv x))) z.
  by move: (@giusti_10_3_orthogonal_square_pullback R m inv hInv ball Y dotY hY v z); rewrite eB.
pose F_Q x := hom_comp (F (inv x)) inv.
pose f_Q x := hom_comp (f (inv x)) inv.
have hMH (G : X -> H) c : MH G c -> MH (fun x => hom_comp (G (inv x)) inv) c.
  move=> hG.
  have h := @giusti_10_3_orthogonal_gradient_square R m inv hInv ball k G c.
  by rewrite eB in h; exact: h hG.1 hG.2.
have hEq := @giusti_10_57_orthogonal_ball_divergence_equation R n k r Q hQ F f hWeak.
have hEq0 phi : is_elliptic_system_test ball phi -> exists z,
    I nu (fun x => elliptic_form_value A (F_Q x) (d ball phi x)) z /\
    I nu (fun x => dotH (f_Q x) (d ball phi x)) z.
  move=> hp0; have [z [hz hData]] := hEq phi hp0.
  have eA : (fun x => elliptic_form_value A (F_Q x) (d ball phi x)) =
      (fun x => dotH (F_Q x) (d ball phi x)) by apply: funext=> x; rewrite hA.
  by exists z; rewrite eA.
have hApprox j := @giusti_10_3_orthogonal_ball_approximation R n k r Q hQ u F
  (theta j) (a_j j) (b_j j) (hSmooth j) (hAE j).1 (hAE j).2 (hDE j).1 (hDE j).2.
have hFMax x : NH (f_Q x) <= vmax.
  by rewrite /f_Q (@giusti_10_3_orthogonal_gradient_norm R m k inv hInv); exact: hLoad.
have [L [b0 [hb0 hB]]] := @hPole u_Q F_Q f_Q theta_Q a b f0 a_j b_j vmax
  (hMY u a hu.1 hu.2) (hMH F b hF) (hMH f f0 hf) hVmax hFMax hEq0
  (fun j => (hApprox j).1) (fun j => conj (hApprox j).2.1 (hApprox j).2.2.1)
  (fun j => (hApprox j).2.2.2) hLA hLB s hs hS.
have eUS : (hom_as_linear Q : E -> E) @` (cap p s) = cap p0 s.
  move: (hGeo s); rewrite hPull; by move=> [_ [_ [? _]]].
have hChange := @giusti_10_3_orthogonal_patch_integral R m (hom_as_linear Q) hQ (cap p s)
  (SqH (fun x => F_Q x-L)) b0%:E.
rewrite eUS in hChange.
have hQInv := @euclidean_orthogonal_adjoint_cancel_reverse R m Q hQ.
have hInvQ := @euclidean_orthogonal_adjoint_cancel R m Q hQ.
pose L0 := hom_comp L Q.
have eF x : F_Q (Q x)-L = hom_comp (F x-L0) inv.
  apply: hom_ext=> v.
  change (F (inv (Q x)) (inv v)-L v=F x (inv v)-L (Q (inv v))).
  change (cancel Q inv) in hInvQ.
  change (cancel inv Q) in hQInv.
  by rewrite hInvQ hQInv.
have eSq : (fun x => (NH (F_Q (Q x)-L))^+2) = SqH (fun x => F x-L0).
  by apply: funext=> x; rewrite eF (@giusti_10_3_orthogonal_gradient_norm R m k inv hInv).
have ht := hChange.2 hb0.
rewrite eSq in ht.
exists L0,b0; split=> //.
by move: hB; rewrite (@real_power_natural_exponent R s m (ltW hs)).
Qed.
End BoundaryLaplaceGradientCap.
