(** Giusti (2003), section 8.5 and Theorem 10.3, equations
    (10.12)–(10.13). Transfer the pole estimate to an open
    neighbourhood of any boundary point of the physical ball. *)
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
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryBallRotatedHessian.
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
Variable A : S_m H R^o 2.
Variables (M0 c0 : R).
Hypotheses (hM0 : 0 <= M0) (hA0 : (op A <= M0%:E)%E) (hc0 : 0 < c0)
  (hRank0 : forall v w, c0*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).

Theorem giusti_10_3_ball_boundary_neighbourhood_hessian (p : E) :
  NX p=r ->
  exists (P : set E) s C (hP : forall x, P x -> norm_domain_interior NX P x),
    0 < s /\ 0 <= C /\ P `<=` ball /\ measure_measurable Leb P /\
    (forall x, ball x -> NX (x-p) < s -> P x) /\
    forall (u g : X -> Y) (F : X -> H) (theta : nat -> X -> Y) a b g0 (a_j b_j : nat -> R),
      M nu YT u -> I nu (SqY u) a -> M nu HT F -> I nu (SqH F) b ->
      M nu YT g -> I nu (SqY g) g0 ->
      (forall phi, is_elliptic_system_test ball phi -> exists s : R,
        I nu (fun x => elliptic_form_value A (F x) (d ball phi x)) s /\
        I nu (fun x => dotY (g x) (phi x)) s) ->
      (forall j, is_elliptic_system_test ball (theta j)) ->
      (forall j, M nu YT (fun x => theta j x-u x) /\ I nu (SqY (fun x => theta j x-u x)) (a_j j)) ->
      (forall j, M nu HT (fun x => d ball (theta j) x-F x) /\
        I nu (SqH (fun x => d ball (theta j) x-F x)) (b_j j)) ->
      Lim a_j -> Lim b_j ->
      forall i l j, exists w : X -> R, L (mu P) w /\
        @has_weak_derivative R m P hP 1%N (gt_one_coordinate_multiindex i) (fun x => F x (e l) j) w /\
        exists B, I (mu P) (fun x => (w x)^+2) B /\ 0 <= B <= C*(a+b+g0).
Proof.
move=> hp.
have [q [hq [hqP hCap]]] := @giusti_10_3_rotated_pole_neighbourhood R n r hr p hp.
pose Q := hom_of_linear q.
have hQ : is_orthogonal_map dotX dotX (hom_as_linear Q) := hq.
pose inv := euclidean_rectangular_adjoint Q.
have hInv := @euclidean_orthogonal_adjoint_orthogonal R m Q hQ.
pose A_Q := @giusti_8_5_transformed_form R m k A Q 1.
have hAq := @giusti_10_3_orthogonal_coefficient_bound R m k Q hQ A M0 hM0 hA0.
have hRq := @giusti_10_3_orthogonal_legendre_bound R m k Q hQ A c0 (ltW hc0) hRank0.
have [rho [C0 [hU [hRho [hR [hC0 [hUB [hUM hPole]]]]]]]] :=
  @giusti_10_3_ball_physical_boundary_hessian R n k r hr A_Q M0 c0 hM0 hAq hc0 hRq.
pose U := (@giusti_8_5_ball_boundary_chart R n r @`
  [set x : E | 0 < @coordinate_head R n x /\ NX x < rho]).
pose P := (hom_as_linear Q : E -> E) @^-1` U.
have [hP [hPM [eU _]]] := @giusti_10_3_orthogonal_preimage_patch R m Q hQ U hU hUM.
have hPB : P `<=` ball.
  move=> x hx.
  apply: (@giusti_10_3_orthogonal_ball_equiv R m Q hQ r x).1.
  exact: (@hUB (Q x) hx).
have [s [hs hS]] := @hCap rho hRho hR.
have hTrace x : ball x -> NX (x-p) < s -> P x.
  move=> hx hDist; apply: (@hS x _ hDist).
  change (is_true (`|x:E| < r)) in hx.
  by rewrite inner_norm_topologyE in hx.
have [mass [hm0 hmE]] := @giusti_10_3_ball_restricted_mass R m r P hr hPB.
pose C : R := 2*(m%:R)^+3*C0.
have hC : 0 <= C by rewrite /C mulr_ge0 ?mulr_ge0 ?ler0n ?exprn_ge0.
exists P,s,C,hP; split=> //; split=> //; split=> //; split=> //; split=> //.
move=> u g F theta a b g0 a_j b_j hu hau hF hbf hg hgg hWeak hSmooth hAE hDE hLA hLB i l j.
pose u_Q x := u (inv x).
pose g_Q x := g (inv x).
pose F_Q x := hom_comp (F (inv x)) inv.
pose theta_Q (k0 : nat) x := theta k0 (inv x).
have eB := @giusti_10_3_orthogonal_ball_image R m inv hInv r.
have hMY0 v z := @giusti_10_3_orthogonal_square_pullback R m inv hInv ball Y dotY hY v z.
have hMY v z : M nu YT v -> I nu (SqY v) z ->
    M nu YT (fun x => v (inv x)) /\ I nu (SqY (fun x => v (inv x))) z.
  by move: (hMY0 v z); rewrite eB.
have hMH := @giusti_10_3_orthogonal_gradient_square R m inv hInv ball k F b.
rewrite eB in hMH.
have [hFR hFRI] := hMH hF hbf.
have [huR huRI] := hMY u a hu hau.
have [hgR hgRI] := hMY g g0 hg hgg.
have hWeakR := @giusti_10_3_orthogonal_ball_volume_equation R n k r Q hQ A F g hWeak.
have hApprox k0 := @giusti_10_3_orthogonal_ball_approximation R n k r Q hQ u F
  (theta k0) (a_j k0) (b_j k0) (hSmooth k0) (hAE k0).1 (hAE k0).2 (hDE k0).1 (hDE k0).2.
have [W [hW [B0 [hBI hB]]]] :=
  @hPole u_Q g_Q F_Q theta_Q a b g0 a_j b_j huR huRI hFR hFRI hgR hgRI hWeakR
    (fun k0 => (hApprox k0).1) (fun k0 => conj (hApprox k0).2.1 (hApprox k0).2.2.1)
    (fun k0 => (hApprox k0).2.2.2) hLA hLB.
have [hFU [b0 [hb0I hb0B]]] :=
  @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb ball U hUB hUM F_Q b hFR hFRI.
have hB0 : 0 <= b0.
  have h := @total_integral_nonnegative R E (mu U) _ _ (hm U) (fun x => sqr_ge0 (NH (F_Q x))) hb0I.
  by rewrite lee_fin in h.
have hUP j0 : L (mu U) (fun x => F_Q x (e j0) j).
  exact: (@giusti_10_3_square_moment_entry_bound R E m k (mu U) (hm U)
    F_Q hFU b0 (Num.sqrt b0) j0 j (sqrtr_ge0 _) hb0I ltac:(by rewrite sqr_sqrtr)).1.
have hMoment := @giusti_10_3_hessian_square_split R E n k W.
have hIP : I (mu U) (fun x =>
    @giusti_10_3_tangential_second_square R E n k (fun i l x => [ffun j0 : 'I_k => W i l j0 x]) x+
      (NY ([ffun j0 : 'I_k => W ord0 ord0 j0 x]))^+2) B0.
  have eI : (fun x =>
    @giusti_10_3_tangential_second_square R E n k (fun i l x => [ffun j0 : 'I_k => W i l j0 x]) x+
      (NY ([ffun j0 : 'I_k => W ord0 ord0 j0 x]))^+2) =
      fun x => \sum_(a0 < m) \sum_(b0 < m) \sum_(c < k) (W a0 b0 c x)^+2.
    by apply: funext=> x; exact: hMoment.
  by rewrite eI.
have hWp i0 l0 : L (mu U) (W i0 l0 j) /\
    @has_weak_derivative R m U hU 1%N (gt_one_coordinate_multiindex i0) (fun x => F_Q x (e l0) j) (W i0 l0 j) /\
    (N (mu U) (W i0 l0 j))^+2 <= B0.
  split; first exact: (hW i0 l0 j).1.
  split; first exact: (hW i0 l0 j).2.
  exact: (@giusti_10_3_hessian_component_square_bound R E n k W Leb hLeb U B0
    i0 l0 j hIP (hW i0 l0 j).1).
have [w [hL [hw [B [hBI0 hB0']]]]] :=
  @giusti_10_3_orthogonal_physical_gradient_component R m k Q hQ P U hP hPM eU hU hUM
    mass hm0 hmE F j (fun i l => W i l j) B0 hUP hWp i l.
exists w; split=> //; split=> //; exists B; split=> //.
have /andP[h0 hB0b] := hB0'.
rewrite h0; apply: le_trans hB0b _.
have eC : C*(a+b+g0) = 2*(m%:R)^+3*(C0*(a+b+g0)) by rewrite /C; ring.
rewrite eC.
have hCap0 : B0 <= C0*(a+b+g0) := (andP hB).2.
have hC2 : (0:R) <= 2*(m%:R)^+3 by rewrite mulr_ge0 ?ler0n ?exprn_ge0.
apply: (@ler_wpM2l R (2*(m%:R)^+3) hC2).
exact hCap0.
Qed.
End BoundaryBallRotatedHessian.
