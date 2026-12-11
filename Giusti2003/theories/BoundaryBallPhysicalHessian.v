(** Giusti (2003), section 8.5 and Theorem 10.3, equations
    (10.12)–(10.13). Transfer the full Hessian from the flattened
    pole patch to the corresponding open part of the physical ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanCoordinateSplit FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP CurrentMapDifferential
  EllipticSystemForms SymmetricForms SymmetricOperatorNorm EuclideanRankOneInner
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP ExtendedRealOrderLimit RadialHolderExtensionPolar
  TotalScalarLpUP TotalScalarLpFiniteSeminorm EllipticFiniteTestIntegrals.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz
  BoundaryChartEnergyIntegral BoundaryBallPoleHessian BoundaryNormalSecondEstimate
  BoundaryQuotientComponentBound BoundaryRoundPatchMeasure BoundaryChartGradientField BoundaryTangentialGradientMoment.
From Giusti2003 Require Import BoundaryChartPhysicalPatch BoundaryPhysicalGradientComponent
  BoundaryHessianFullMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryBallPhysicalHessian.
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
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation ball := [set x : E | `|x| < r].
Local Notation fball s := [set x : E | NX x < s].
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation U s := (half `&` fball s).
Local Notation P s := (chart @` U s).
Local Notation D := (@current_map_differential R m m strip chart).
Local Notation Push F := (@giusti_8_5_chart_gradient R n k r D F).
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
Local Notation total W x := (\sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).
Variable A : S_m H R^o 2.
Variables (M0 c0 : R).
Hypotheses (hM0 : 0 <= M0) (hA0 : (op A <= M0%:E)%E) (hc0 : 0 < c0)
  (hRank0 : forall v w, c0*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).

Theorem giusti_10_3_ball_physical_boundary_hessian :
  exists rho C (hP : forall x, P rho x -> norm_domain_interior NX (P rho) x),
    0 < rho /\ rho < r/2 /\ 0 <= C /\
    P rho `<=` ball /\ measure_measurable Leb (P rho) /\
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
      exists W : 'I_m -> 'I_m -> 'I_k -> X -> R,
        (forall i l j, L (mu (P rho)) (W i l j) /\ @has_weak_derivative R m (P rho) hP
          1%N (gt_one_coordinate_multiindex i) (fun x => F x (e l) j) (W i l j)) /\
        exists B, I (mu (P rho)) (fun x => total W x) B /\ 0 <= B <= C*(a+b+g0).
Proof.
have [rho [C0 [hU [hRho [hR [hC0 hPole]]]]]] :=
  @giusti_10_3_ball_pole_weak_hessian R n k r hr A M0 c0 hM0 hA0 hc0 hRank0.
have hStrip : small `<=` strip.
  move=> x hx.
  have hHalf : r/2 < r by rewrite ltr_pdivrMr ?ltr0n // mulrDr !mulr1 ltrDl.
  change (is_true (inner_norm (@euclidean_inner_productP R n) (@coordinate_tail R n x) < r)).
  rewrite -inner_norm_topologyE.
  exact: lt_trans hx hHalf.
have [hU0 [hUM [hP [hPM [hUS [hPS [hPQ [eU [mass [hm0 [hmU hmP]]]]]]]]]]] :=
  @giusti_10_3_physical_patch_geometry R n r rho hr hRho hR hStrip.
have [C1 [hC1 [hDb hDl]]] := @giusti_10_3_physical_chart_differential R n r rho hr hRho hR hStrip.
pose K0 : R := m%:R*(Num.sqrt m%:R*3)^+2.
pose C2 : R := 2*(m%:R)^+2*(9*(9* m%:R*C0)+C1^+2*K0).
pose C : R := m%:R* m%:R*k%:R*C2.
have hK0 : 0 <= K0 := mulr_ge0 (ler0n R m) (sqr_ge0 _).
have hC2 : 0 <= C2.
  exact: mulr_ge0 (mulr_ge0 (ler0n R 2) (sqr_ge0 _))
    (addr_ge0 (mulr_ge0 (ler0n R 9) (mulr_ge0 (mulr_ge0 (ler0n R 9) (ler0n R m)) hC0))
      (mulr_ge0 (sqr_ge0 _) hK0)).
have hC : 0 <= C := mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R m) (ler0n R m)) (ler0n R k)) hC2.
have hPB : P rho `<=` ball.
  move=> x hx; by change (is_true (`|x:E| < r)); rewrite inner_norm_topologyE; exact: @hPQ x hx.
exists rho,C,hP; split=> //; split=> //; split=> //; split=> //; split=> //.
move=> u g F theta a b g0 a_j b_j hu hau hF hbf hg hgg hWeak hSmooth hAE hDE hLA hLB.
have [W0 [hFL [hW0 [H0 [hH0 hH0B]]]]] :=
  @hPole u g F theta a b g0 a_j b_j hu hau hF hbf hg hgg hWeak hSmooth hAE hDE hLA hLB.
have hRound := @giusti_10_3_round_patch_measurable R n rho.
have hBound x (hx : fball rho x) : `|x:E| < r/2.
  by rewrite inner_norm_topologyE; exact: lt_trans hx hR.
have [hXF [d0 [hd0 hD0]]] := @giusti_8_5_chart_gradient_field_moment R n k r hr
  (fball rho) hRound hBound hStrip F b hF hbf.
have /andP[hdpos hdB] := hD0.
have hFE i j : L (mu (U rho)) (fun x => Push F x (e i) j) /\
    (N (mu (U rho)) (fun x => Push F x (e i) j))^+2 <= K0*b.
  have [hLP hN] := @giusti_10_3_square_moment_entry_bound R E m k (mu (U rho)) (hm (U rho))
    (Push F) hXF d0 (Num.sqrt d0) i j (sqrtr_ge0 _) hd0 ltac:(by rewrite sqr_sqrtr).
  split=> //.
  have hN0 := (@giusti_10_3_scalar_lp_quadratic_moment R E (mu (U rho)) (hm (U rho)) _ hLP).2.
  have hN2 : (N (mu (U rho)) (fun x => Push F x (e i) j))^+2 <= d0.
    by rewrite -(sqr_sqrtr hdpos) (ler_sqr hN0 (sqrtr_ge0 _)).
  exact: le_trans hN2 hdB.
pose budget := a+b+g0.
have hW1 i l j : (N (mu (U rho)) (W0 i l j))^+2 <= C0*budget.
  exact: le_trans (@giusti_10_3_hessian_component_square_bound R E n k W0 Leb hLeb
    (U rho) H0 i l j hH0 (hW0 i l j).1) hH0B.
have hWeak0 i l j :
    @has_weak_derivative R m (U rho) hU0 1%N (gt_one_coordinate_multiindex i)
      (fun x => Push F x (e l) j) (W0 i l j).
  by have -> : hU0=hU := Prop_irrelevance _ _; exact: (hW0 i l j).2.
have nonneg (V : lmodType R) (dot0 : V -> V -> R) (hV : is_inner_product dot0) (v : E -> V) s :
    I nu (fun x => (inner_norm hV (v x))^+2) s -> 0 <= s.
  move=> hs.
  have h := @total_integral_nonnegative R E nu _ _ (hm ball) (fun x => sqr_ge0 (inner_norm hV (v x))) hs.
  by rewrite lee_fin in h.
have ha := nonneg Y dotY hY u a hau.
have hb := nonneg H dotH hH F b hbf.
have hgpos := nonneg Y dotY hY g g0 hgg.
have hBbudget : b <= budget by rewrite /budget [a+b]addrC -addrA lerDl addr_ge0.
pose J := [the finType of ('I_m * 'I_m * 'I_k)%type].
have hEach (q : J) : exists p : (X -> R)*R, L (mu (P rho)) p.1 /\
    @has_weak_derivative R m (P rho) hP 1%N (gt_one_coordinate_multiindex q.1.1)
      (fun x => F x (e q.1.2) q.2) p.1 /\
    I (mu (P rho)) (fun x => (p.1 x)^+2) p.2 /\ 0 <= p.2 <= C2*budget.
  have [v [hv [hD [t [ht hT]]]]] :=
    @giusti_10_3_physical_gradient_component R n k r hr (U rho) (P rho)
      hU0 hUM hP hPS hStrip hPM eU mass hm0 hmP C1 hC1 hDb hDl F q.2
      (fun i l => W0 i l q.2) (K0*b) (C0*budget) (fun i => hFE i q.2)
      (fun i l => conj (hW0 i l q.2).1 (conj (hWeak0 i l q.2) (hW1 i l q.2))) q.1.1 q.1.2.
  exists (v,t); split=> //; split=> //; split=> //.
  have /andP[ht0 htB] := hT.
  rewrite ht0; apply: le_trans htB _.
  have eC : C2*budget = 2*(m%:R)^+2*(9*(9* m%:R*(C0*budget))+C1^+2*(K0*budget)).
    by rewrite /C2; ring.
  rewrite eC.
  apply: (@ler_wpM2l R (2*(m%:R)^+2) (mulr_ge0 (ler0n R 2) (sqr_ge0 _))).
  rewrite lerD2l.
  exact: (@ler_wpM2l R (C1^+2) (sqr_ge0 _) _ _ (@ler_wpM2l R K0 hK0 _ _ hBbudget)).
have [p hp] := choice hEach.
pose W i l j := (p (i,l,j)).1.
exists W; split; first by move=> i l j; exact: (conj (hp (i,l,j)).1 (hp (i,l,j)).2.1).
pose B := \sum_(q : J) (p q).2.
exists B; split.
- have hI := @elliptic_finite_test_integrals_sum R E (mu (P rho)) (hm (P rho)) J
    (fun q x => ((p q).1 x)^+2) (fun q => (p q).2) (fun q => (hp q).2.2.1).
  have eB : (fun x => total W x) = fun x => \sum_(q : J) ((p q).1 x)^+2.
    apply: funext=> x; rewrite !pair_bigA.
    apply: eq_bigr=> q _.
    case: q=> [pair j]; case: pair=> [i l].
    by [].
  by rewrite eB.
have h0 : 0 <= B by apply: sumr_ge0=> q _; exact: (andP (hp q).2.2.2).1.
rewrite h0; have hB : B <= \sum_(q : J) C2*budget.
  by apply: ler_sum=> q _; exact: (andP (hp q).2.2.2).2.
apply: le_trans hB _.
rewrite sumr_const !card_prod !card_ord -mulr_natr !natrM.
have e : (C2*budget)*(m%:R * m%:R * k%:R) = C*budget by rewrite /C; ring.
by rewrite e.
Qed.
End BoundaryBallPhysicalHessian.
