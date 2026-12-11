(** Giusti (2003), Theorem 10.3, equation (10.13). Combine
    the boundary neighbourhoods and the interior estimate for
    the constant-coefficient zero-trace ball volume problem. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP NormBoundedLinearTopology
  CurrentMapDifferential EllipticSystemForms SymmetricForms SymmetricOperatorNorm EuclideanRankOneInner
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP ExtendedRealOrderLimit RadialHolderExtensionPolar
  TotalScalarLpUP EllipticFiniteTestIntegrals.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevLocalIntegrability.
From Giusti2003 Require Import BoundaryRoundPatchMeasure BoundaryFiniteVariableCaps
  BoundaryFiniteCoverCells BoundaryFiniteCoverWeakDerivative BoundaryQuotientComponentBound.
From Giusti2003 Require Import BoundaryBallRestrictedMass BoundaryBallRotatedHessian BoundaryBallInteriorHessian.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryBallVolumeHessian.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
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
Local Notation ball := [set x : E | `|x| < r].
Local Notation mu Q := (measure_restrict Leb Q).
Local Notation hm Q := (measure_restrict_is_measure hLeb Q).
Local Notation nu := (mu ball).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma T f := (is_measure_measurable_function gamma (partial_function_total (f : E -> T))).
Local Notation L gamma := (total_scalar_lp gamma (2:R)%:E).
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


Local Notation T := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation Interior P := (forall x, P x -> norm_domain_interior NX P x).
Local Notation WD P hP F i l j w := (@has_weak_derivative R m P hP 1%N
  (gt_one_coordinate_multiindex i) (fun x => F x (e l) j) w).
Local Notation budget a b g0 := (a+b+g0).
Local Notation total W x := (\sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).

Local Definition ball_volume_hessian_bound (P : set E) C : Prop :=
  exists hP : Interior P,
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

Theorem giusti_10_3_ball_volume_hessian :
  exists C (hB : Interior ball), 0 <= C /\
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
        (forall i l j, L nu (W i l j) /\ WD ball hB F i l j (W i l j)) /\
        exists B, I nu (fun x => total W x) B /\ 0 <= B <= C*(a+b+g0).
Proof.
pose near (p : E) (D : (set E * (R * R))%type) :=
  NX p=r -> 0 < D.2.1 /\ 0 <= D.2.2 /\ D.1 `<=` ball /\
    measure_measurable Leb D.1 /\
    (forall x, ball x -> NX (x-p) < D.2.1 -> D.1 x) /\
    ball_volume_hessian_bound D.1 D.2.2.
have ex_patch p : exists D, near p D.
  case: (pselect (NX p=r))=> hp; last by exists (set0,(1,0)).
  have [P [s [C [hP [hs [hC [hSub [hPM [hCap hLoc]]]]]]]]] :=
    @giusti_10_3_ball_boundary_neighbourhood_hessian R n k r hr A M0 c0 hM0 hA0 hc0 hRank0 p hp.
  by exists (P,(s,C))=> _; repeat split=> //; exists hP.
have [neighbourhood hNear] := choice ex_patch.
pose radius p := (neighbourhood p).2.1.
have hRadius p : NX p=r -> 0 < radius p by move=> hp; exact: (hNear p hp).1.
have [S [hS [r0 [hr0 [hr0r hCover0]]]]] := @giusti_10_3_finite_variable_caps R m r hr radius hRadius.
have [C0 [h0 [hC0 [hM0B hInn]]]] := @giusti_10_1_ball_interior_hessian
  R n k r hr A M0 c0 hM0 hA0 hc0 hRank0 r0 hr0 hr0r.
pose inner : set E := [set x : E | `|x| < r0].
pose K := [the finType of (@fset_sub_type E S)].
pose J := [the finType of 'I_(#|K|).+1].
pose point (j : 'I_(#|K|)) : E := val (@enum_val K predT j).
have hPoint j : NX (point j)=r.
  exact: (hS (point j) (valP (@enum_val K predT j))).
pose P (j : J) : set E :=
  if unlift ord0 j is Some i then (neighbourhood (point i)).1 else inner.
pose c (j : J) : R :=
  if unlift ord0 j is Some i then (neighbourhood (point i)).2.2 else C0.
have hCS j : 0 <= c j.
  rewrite /c; case: (unlift ord0 j)=> [i|] //.
  exact: (hNear (point i) (hPoint i)).2.1.
have hPB j : P j `<=` ball.
  rewrite /P; case: (unlift ord0 j)=> [i|].
  - exact: (hNear (point i) (hPoint i)).2.2.1.
  move=> x hx.
  have hx0 : `|x:E| < r0 := hx.
  change (is_true (`|x:E| < r)).
  exact: lt_trans hx0 hr0r.
have hPM j : measure_measurable Leb (P j).
  rewrite /P; case: (unlift ord0 j)=> [i|] //.
  exact: (hNear (point i) (hPoint i)).2.2.2.1.
have hCover : ball `<=` \bigcup_j P j.
  move=> x hx.
  have hx0 : NX x < r by move: hx; rewrite /ball /= inner_norm_topologyE.
  case: (hCover0 x hx0)=> [hInner|[p [hp hCap]]].
  - exists ord0=> //; rewrite /P unlift_none /inner /= inner_norm_topologyE.
    exact: hInner.
  pose j := @enum_rank K (Sub p hp).
  have ePoint : point j=p by rewrite /point /j enum_rankK.
  exists (lift ord0 j)=> //; rewrite /P liftK.
  apply: (hNear (point j) (hPoint j)).2.2.2.2.1=> //.
  by rewrite ePoint.
have hLocal j : ball_volume_hessian_bound (P j) (c j).
  rewrite /P /c; case: (unlift ord0 j)=> [i|].
  - exact: (hNear (point i) (hPoint i)).2.2.2.2.2.
  exists h0.
  move=> u g F theta a b g0 a_j b_j hu hau hF hb hg hgg hW th hE hD hA hB i l j0.
  have [w [hw [hWeak [B [hBI /andP[hB0 hBC]]]]]] :=
    @hInn u g F theta a b g0 a_j b_j hu hau hF hb hg hgg hW th hE hD hA hB i l j0.
  have ha := @total_integral_nonnegative R E nu _ _ (hm ball) (fun x => sqr_ge0 (NY (u x))) hau.
  rewrite lee_fin in ha.
  exists w; split=> //; split=> //; exists B; split=> //; rewrite hB0.
  apply: le_trans hBC _.
  by apply: (@ler_wpM2l R C0 hC0); rewrite -addrA lerDr.
have hPo j : open (P j : set T).
  have [hI _] := hLocal j.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX (inner_norm_real_norm hX) (P j) x).1
    (hI x hx).
have hBI : Interior ball.
  move=> x; have eB : (ball : set E) = [set y : E | NX y < r].
    by apply/seteqP; split=> y; rewrite /ball /= inner_norm_topologyE.
  rewrite eB; exact: (@giusti_10_3_round_patch_interior R n r x).
have [mass [hm0 hmB]] := @giusti_10_3_ball_restricted_mass R m r ball hr (fun _ hx => hx).
have [cells [hCP [hCM [hDisj hUnion]]]] :=
  @giusti_10_3_finite_cover_cells R E (#|K|) Leb hLeb ball P hPB hPM hCover.
have hCells : ball `<=` \bigcup_j cells j by rewrite -hUnion.
pose C1 := \sum_(j : J) c j.
have hC1 : 0 <= C1 by apply: sumr_ge0=> j _; exact: hCS.
pose C : R := m%:R * m%:R * k%:R * C1.
have hC : 0 <= C by rewrite /C !mulr_ge0 ?ler0n.
exists C,hBI; split=> //.
move=> u g F theta a b g0 a_j b_j hu hau hF hb hg hgg hW th hE hD hA hB.
have hB0 : 0 <= b.
  have h := @total_integral_nonnegative R E nu _ _ (hm ball) (fun x => sqr_ge0 (NH (F x))) hb.
  by rewrite lee_fin in h.
have hp : (1:R) < 2 by rewrite ltr1n.
have hEach i l j : exists (D : ((X -> R)*R)%type),
    L nu D.1 /\ WD ball hBI F i l j D.1 /\
    I nu (fun x => (D.1 x)^+2) D.2 /\ 0 <= D.2 <= C1*budget a b g0.
  pose alpha := gt_one_coordinate_multiindex i.
  pose f x := F x (e l) j.
  have hfL : L nu f.
    exact: (@giusti_10_3_square_moment_entry_bound R E m k nu (hm ball) F hF b
      (Num.sqrt b) l j (sqrtr_ge0 _) hb ltac:(by rewrite sqr_sqrtr)).1.
  have hf := @gt_7_22_lp_locally_integrable R m ball 2 mass f hp hm0 hmB hfL.
  pose hI := @giusti_10_3_cover_patch_interior R m J P hPo.
  have hWloc v : exists (D : ((X -> R)*R)%type),
      L (mu (P v)) D.1 /\ WD (P v) (hI v) F i l j D.1 /\
      I (mu (P v)) (fun x => (D.1 x)^+2) D.2 /\ 0 <= D.2 <= c v*budget a b g0.
    have [hV hLoc] := hLocal v.
    have [w [hL [hWeak [B [hI0 hBd]]]]] :=
      @hLoc u g F theta a b g0 a_j b_j hu hau hF hb hg hgg hW th hE hD hA hB i l j.
    have eVI : hI v = hV by apply: Prop_irrelevance.
    by exists (w,B); rewrite eVI.
  have [D hD0] := choice hWloc.
  have [w [hw [hwW [B [hBInt /andP[hBPos hBLe]]]]]] :=
    @giusti_10_3_finite_cover_weak_derivative R m J ball hBI P cells hPo hPB hPM
      hCP hCM hDisj hCells 1%N alpha f (fun v => (D v).1) mass (fun v => (D v).2)
      hm0 hmB hf (fun v => conj (hD0 v).1 (hD0 v).2.2.1) (fun v => (hD0 v).2.1).
  exists (w,B); split=> //; split=> //; split=> //=; rewrite hBPos.
  apply: le_trans hBLe _; rewrite /C1 mulr_suml.
  by apply: ler_sum=> v _; exact: (andP (hD0 v).2.2.2).2.
pose IJK := [the finType of ('I_m * 'I_m * 'I_k)%type].
have hComponents (q : IJK) := @hEach q.1.1 q.1.2 q.2.
have [p hpC] := choice hComponents.
pose W i l j := (p (i,l,j)).1.
exists W; split; first by move=> i l j; exact: (conj (hpC (i,l,j)).1 (hpC (i,l,j)).2.1).
pose B := \sum_(q : IJK) (p q).2.
exists B; split.
- have hI := @elliptic_finite_test_integrals_sum R E nu (hm ball) IJK
    (fun q x => ((p q).1 x)^+2) (fun q => (p q).2) (fun q => (hpC q).2.2.1).
  have eB : (fun x => total W x) = fun x => \sum_(q : IJK) ((p q).1 x)^+2.
    apply: funext=> x; rewrite !pair_bigA.
    apply: eq_bigr=> q _.
    case: q=> [pair j]; case: pair=> [i l].
    by [].
  by rewrite eB.
have hNonneg : 0 <= B by apply: sumr_ge0=> q _; exact: (andP (hpC q).2.2.2).1.
rewrite hNonneg; have hBnd : B <= \sum_(q : IJK) C1*budget a b g0.
  by apply: ler_sum=> q _; exact: (andP (hpC q).2.2.2).2.
apply: le_trans hBnd _.
rewrite sumr_const !card_prod !card_ord -mulr_natr !natrM.
have e : (C1*budget a b g0)*(m%:R * m%:R * k%:R) = C*budget a b g0 by rewrite /C; ring.
by rewrite e.
Qed.
End BoundaryBallVolumeHessian.
