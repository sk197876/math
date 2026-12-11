(** Giusti (2003), section 10.3. Apply the pole estimate to the
    Laplace system in orthogonal coordinates at any point of the sphere. *)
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
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryLaplaceCapMoments.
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

Theorem giusti_10_13_laplace_boundary_cap_moments :
  exists rho C, 0 < rho /\ 0 <= C /\
    forall (u g : X -> Y) (F : X -> H) (theta : nat -> X -> Y)
      (W : 'I_m -> 'I_m -> 'I_k -> X -> R) a b g0 (a_j b_j : nat -> R) vmax,
      M nu YT u -> I nu (SqY u) a -> M nu HT F -> I nu (SqH F) b ->
      M nu YT g -> I nu (SqY g) g0 -> 0 <= vmax -> (forall x, NY (g x) <= vmax) ->
      (forall phi, is_elliptic_system_test ball phi -> exists s : R,
        I nu (fun x => dotH (F x) (d ball phi x)) s /\ I nu (fun x => dotY (g x) (phi x)) s) ->
      (forall j, is_elliptic_system_test ball (theta j)) ->
      (forall j, M nu YT (fun x => theta j x-u x) /\ I nu (SqY (fun x => theta j x-u x)) (a_j j)) ->
      (forall j, M nu HT (fun x => d ball (theta j) x-F x) /\ I nu (SqH (fun x => d ball (theta j) x-F x)) (b_j j)) ->
      Lim a_j -> Lim b_j ->
      (forall i l j, @has_weak_derivative R m ball hB 1%N
        (gt_one_coordinate_multiindex i) (fun x => F x (e l) j) (W i l j)) ->
      forall p s, NX p=r -> 0 < s -> s <= rho ->
        exists L q, I (mu (cap p s)) (S W L) q /\ q <= C*(2*(a+b+g0)+vmax^+2)*s^+m.
Proof.
have [A [hA hOp]] := @elliptic_inner_two_form_exists R H dotH hH.
have hRank v w : 1*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w).
  rewrite mul1r hA (@euclidean_rank_one_inner_pairing R m k v w w).
  by rewrite (inner_norm_sqr hX v) (inner_norm_sqr hY w).
have [rho [C0 [hRho [hC0 hPole]]]] :=
  @giusti_10_13_pole_physical_hessian_endpoint R n k r hr A 1 1 ler01 hOp ltr01 hRank.
pose C := #|J|%:R*#|J0|%:R*C0.
have hCfac : 0 <= #|J|%:R*#|J0|%:R := mulr_ge0 (ler0n R _) (ler0n R _).
exists rho,C; split=> //; split; first exact (mulr_ge0 hCfac hC0).
move=> u g F theta W a b g0 a_j b_j vmax hu ha hF hb hg hg0 hVmax hLoad hWeak hSmooth hAE hDE hLA hLB hWD p s hp hs hS.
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
pose g_Q x := g (inv x).
pose F_Q x := hom_comp (F (inv x)) inv.
pose theta_Q (k0 : nat) x := theta k0 (inv x).
have eB := @giusti_10_3_orthogonal_ball_image R m inv hInv r.
have hMY v z : M nu YT v -> I nu (SqY v) z -> M nu YT (fun x => v (inv x)) /\ I nu (SqY (fun x => v (inv x))) z.
  by move: (@giusti_10_3_orthogonal_square_pullback R m inv hInv ball Y dotY hY v z); rewrite eB.
have hMH := @giusti_10_3_orthogonal_gradient_square R m inv hInv ball k F b.
rewrite eB in hMH.
have [hFR hFRI] := hMH hF hb.
have hEq phi (hPhi : is_elliptic_system_test ball phi) : exists z,
    I nu (fun x => elliptic_form_value A (F x) (d ball phi x)) z /\ I nu (fun x => dotY (g x) (phi x)) z.
  have [z [hz hzg]] := hWeak phi hPhi.
  exists z; split; last exact hzg.
  have eA : (fun x => elliptic_form_value A (F x) (d ball phi x)) =
      (fun x => dotH (F x) (d ball phi x)).
    by apply: funext=> x; rewrite hA.
  by rewrite eA.
have hWR := @giusti_10_3_orthogonal_ball_volume_equation R n k r Q hQ A F g hEq.
have hEqR phi (hPhi : is_elliptic_system_test ball phi) : exists z,
    I nu (fun x => elliptic_form_value A (F_Q x) (d ball phi x)) z /\ I nu (fun x => dotY (g_Q x) (phi x)) z.
  have [z [hz hgZ]] := hWR phi hPhi.
  have e : (fun x => elliptic_form_value (@giusti_8_5_transformed_form R m k A Q 1) (F_Q x) (d ball phi x)) =
      fun x => elliptic_form_value A (F_Q x) (d ball phi x).
    apply: funext=> x.
    exact: (@giusti_10_63_orthogonal_laplace_form R m k Q hQ A hA).
  by rewrite e in hz; exists z.
have hApprox k0 := @giusti_10_3_orthogonal_ball_approximation R n k r Q hQ u F
  (theta k0) (a_j k0) (b_j k0) (hSmooth k0) (hAE k0).1 (hAE k0).2 (hDE k0).1 (hDE k0).2.
have [V [hV hMoment]] := @hPole u_Q g_Q F_Q theta_Q a b g0 a_j b_j vmax
  (hMY u a hu ha) (conj hFR hFRI) (hMY g g0 hg hg0) hVmax (fun x => hLoad (inv x)) hEqR
  (fun j => (hApprox j).1) (fun j => conj (hApprox j).2.1 (hApprox j).2.2.1)
  (fun j => (hApprox j).2.2.2) hLA hLB.
pose P := cap p rho.
pose U := cap p0 rho.
have [hP [hPM [eU _]]] : (forall x, P x -> norm_domain_interior NX P x) /\
    measure_measurable Leb P /\ (hom_as_linear Q : E -> E) @` P = U /\ Leb P=Leb U.
  by move: (hGeo rho); rewrite hPull.
have hUB : U `<=` ball by rewrite eBall; move=> x [_ hx].
have hPB : P `<=` ball by rewrite eBall; move=> x [_ hx].
have [mass [hm0 hmE]] := @giusti_10_3_ball_restricted_mass R m r P hr hPB.
have [hFU [bf [hbf _]]] :=
  @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb ball U hUB (hMeas p0 rho) F_Q b hFR hFRI.
have hbf0 : 0 <= bf.
  have h := @total_integral_nonnegative R E (mu U) _ _ (hm U) (fun x => sqr_ge0 (NH (F_Q x))) hbf.
  by rewrite lee_fin in h.
have hUP l j : L (mu U) (fun x => F_Q x (e l) j).
  exact: (@giusti_10_3_square_moment_entry_bound R E m k (mu U) (hm U)
    F_Q hFU bf (Num.sqrt bf) l j (sqrtr_ge0 _) hbf ltac:(by rewrite sqr_sqrtr)).1.
pose V0 i l j x := \sum_o Q (e l) o*(\sum_d V d o j (Q x)*Q (e i) d).
have hV0 i l j := @giusti_10_63_orthogonal_hessian_formula R m k Q hQ P U hP hPM eU
  (@giusti_10_13_pole_ball_interiors R n r rho) (hMeas p0 rho) mass hm0 hmE F j
  (fun i l => V i l j) (fun l => hUP l j) (fun i l => hV i l j) i l.
have hAe i l j : measure_almost_everywhere (mu P) [set x : E | V0 i l j x=W i l j x].
  apply: (@giusti_10_3_local_weak_derivative_unique R m P hP hPM 1%N
    (gt_one_coordinate_multiindex i) _ _ _ (hV0 i l j).2).
  exact: (@giusti_10_3_weak_derivative_restrict R m P ball hP hB hPB 1%N _ _ _ (hWD i l j)).
have hSub : cap p s `<=` P.
  move=> x [hx hB0]; split=> //.
  exact: lt_le_trans hx hS.
have hLp i l j : L (mu (cap p s)) (V0 i l j).
  have h := @gt_7_2_restriction_lp_bound R E (mu P) (hm P) 2 ltac:(by rewrite ler1n)
    (cap p s) (@measure_restrict_measurable R E Leb P (cap p s) (hMeas p s)) (V0 i l j) (hV0 i l j).1.
  rewrite (@measure_restrict_nested_subset R E Leb P (cap p s) hSub) in h.
  exact: h.1.
have [Ls [bS [hbS hbS0]]] := @hMoment s hs hS.
have [massS [hmS0 hmSE]] := @giusti_10_3_ball_restricted_mass R m r (cap p s) hr
  (subset_trans hSub hPB).
have eUS : (hom_as_linear Q : E -> E) @` (cap p s) = cap p0 s.
  move: (hGeo s); rewrite hPull; by move=> [_ [_ [? _]]].
have [z [hz hZ]] := @giusti_10_63_orthogonal_hessian_centred_moment R m k Q hQ (cap p s) V Ls
  massS hmS0 hmSE bS hLp ltac:(by rewrite eUS).
pose L0 i l j := \sum_o Q (e l) o*(\sum_d Ls d o j*Q (e i) d).
exists L0,z; split; last first.
  apply: le_trans hZ _.
  have h := ler_wpM2l hCfac hbS0.
  rewrite (@real_power_natural_exponent R s m (ltW hs)) in h.
  have eR : #|J|%:R*#|J0|%:R*(C0*(2*(a+b+g0)+vmax^+2)*s^+m) =
      C*(2*(a+b+g0)+vmax^+2)*s^+m by rewrite /C; ring.
  by rewrite eR in h.
apply: (@measure_integral_almost_equal R E (mu (cap p s)) (hm (cap p s)) _ _ _ hz).
have hAll := @measure_almost_everywhere_countable R E J (mu P) (hm P) setT
  (fun v => [set x : E | V0 v.1.1 v.1.2 v.2 x=W v.1.1 v.1.2 v.2 x])
  (finite_set_countable (@finite_finset J setT)) (fun v _ => hAe v.1.1 v.1.2 v.2).
have hAllS := @almost_everywhere_for_restricted_measure R E (mu P) (hm P) (cap p s) _ hAll.
rewrite (@measure_restrict_nested_subset R E Leb P (cap p s) hSub) in hAllS.
apply: (@measure_almost_everywhere_mono R E (mu (cap p s)) (hm (cap p s)) _ _ _ hAllS)=> x hx.
exists ((S W L0 x)%:E); rewrite !real_total_integrand_graph; split=> //.
congr (_%:E).
apply: eq_bigr=> i _; apply: eq_bigr=> l _; apply: eq_bigr=> j _.
have ee := hx ((i,l),j) Logic.I.
change (V0 i l j x=W i l j x) in ee.
change ((V0 i l j x-L0 i l j)^+2 = (W i l j x-L0 i l j)^+2).
by rewrite ee.
Qed.
End BoundaryLaplaceCapMoments.
