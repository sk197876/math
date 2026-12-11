(** Giusti (2003), section 10.2, (10.34)–(10.35).
    Apply the quadratic Hessian estimate at unit radius and
    return to the original ball. The factors from the change of
    volume and from differentiating cancel in the load budget. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureRestriction MeasureIntegralUP
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  ExtendedRealOrderLimit SymmetricForms SymmetricOperatorNorm EllipticSystemForms CurrentMapDifferential
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryBallVolumeHessian BoundaryGradientCoordinateLtwo
  BoundaryTangentialGradientMoment.
From Giusti2003 Require Import InteriorBallHomothety InteriorHomothetyMoments
  InteriorHomothetyVolumeEquation InteriorHomothetyApproximation InteriorHomothetyWeakDerivative.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorBallHessianScaling.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B r := [set x : E | NX (x-0)<r].
Local Notation hB r := (@giusti_10_35_ball_open_interior R m (0:E) r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation MY W f a := (M W YT f /\ I W (fun x => (NY (f x))^+2) a).
Local Notation MH W f a := (M W HT f /\ I W (fun x => (NH (f x))^+2) a).
Local Notation D W f := (@current_map_differential R m k W f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation e := (@coordinate_basis R m).
Local Notation L W := (total_scalar_lp (mu W) (2:R)%:E).
Local Notation Wsq W x := (\sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).
Local Notation wd r F i l j w := (@has_weak_derivative R m (B r) (hB r) 1%N
  (gt_one_coordinate_multiindex i) (fun x => F x (e l) j) w).
Variables (A : S_m H R^o 2) (M0 c : R).
Hypotheses (hM : 0 <= M0) (hA : (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M0%:E)%E)
  (hc : 0 < c) (hRank : forall v w, c * (NX v)^+2 * (NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).
Local Notation a := (elliptic_form_value A).
Local Notation C0 := (2 * (c^-1)^+2).

Theorem giusti_10_34_scaled_ball_hessian :
  exists C, 0 <= C /\ forall r, 0 < r ->
    forall (u g : X -> Y) (F : X -> H) (theta : nat -> X -> Y) p b g0 (a_j b_j : nat -> R),
      MY (B r) u p -> MH (B r) F b -> MY (B r) g g0 ->
      p <= r^+2 * b -> b <= C0 * r^+2 * g0 ->
      (forall phi, is_elliptic_system_test (B r) phi -> exists s : R,
        I (B r) (fun x => a (F x) (D (B r) phi x)) s /\ I (B r) (fun x => dotY (g x) (phi x)) s) ->
      (forall j, is_elliptic_system_test (B r) (theta j)) ->
      (forall j, MY (B r) (fun x => theta j x-u x) (a_j j)) ->
      (forall j, MH (B r) (fun x => D (B r) (theta j) x-F x) (b_j j)) ->
      Lim a_j -> Lim b_j ->
      exists (W : 'I_m -> 'I_m -> 'I_k -> X -> R) h,
        (forall i l j, L (B r) (W i l j) /\ wd r F i l j (W i l j)) /\
        I (B r) (fun x => Wsq W x) h /\ 0 <= h <= C * g0.
Proof.
have [K [hU [hK hHess]]] := @giusti_10_3_ball_volume_hessian R n k 1 ltr01 A M0 c hM hA hc hRank.
pose C := K * (2 * C0+1).
have hC0 : 0 <= (C0 : R) := mulr_ge0 (ler0n R 2) (sqr_ge0 _).
have eU : [set x : E | `|x|<1] = B 1.
  by apply/seteqP; split=> x; rewrite /= subr0 inner_norm_topologyE.
move: hU hHess; rewrite eU=> hU hHess.
exists C; split; first exact: mulr_ge0 hK (addr_ge0 (mulr_ge0 (ler0n R 2) hC0) ler01).
move=> r hr u g F theta p b g0 a_j b_j hu hF hg hp hb hEq ht ha hb' hLa hLb.
pose tau x := (r*:x : E).
pose inv x := (r^-1*:x : E).
pose s := (r^+m)^-1.
pose p0 := (r^-1)^+2 * (s * p).
pose b0 := s * b.
pose g1 := r^+2 * (s * g0).
pose u0 x := r^-1*:u (tau x).
pose F0 x := F (tau x).
pose g0f x := r*:g (tau x).
pose theta0 j x := r^-1*:theta j (tau x).
have heP : tau @^-1` (B r) = B 1.
  by have h := @giusti_10_35_ball_homothety_preimage R m r 1 hr; rewrite mulr1 in h.
have hP x (hx : (tau @^-1` B r) x) : norm_domain_interior NX (tau @^-1` B r) x.
  move: hx; rewrite heP.
  exact (@giusti_10_35_ball_open_interior R m (0:E) 1 x).
have hU0 := @giusti_10_35_dilated_quadratic_moment R n r hr (B r) Y _ hY u p r^-1 hu.
have hF0 := @giusti_10_35_dilated_quadratic_moment R n r hr (B r) H _ hH F b 1 hF.
have hG0 := @giusti_10_35_dilated_quadratic_moment R n r hr (B r) Y _ hY g g0 r hg.
have eF0 : (fun x => (1:R)*:F (tau x)) = F0 by apply: funext=> x; rewrite scale1r.
change (MY (tau @^-1` B r) u0 p0) in hU0.
change (MH (tau @^-1` B r) (fun x => (1:R)*:F (tau x)) (1^+2 * b0)) in hF0.
change (MY (tau @^-1` B r) g0f g1) in hG0.
rewrite heP in hU0 hF0 hG0.
have eF2 := congr1 (fun G : E -> H => fun x => (NH (G x))^+2) eF0.
rewrite eF0 eF2 expr1n mul1r in hF0.
have hW0 := @giusti_10_35_dilated_volume_equation R n k r hr (B r) (hB r) A F g hEq.
change (forall phi, is_elliptic_system_test (tau @^-1` B r) phi -> exists v : R,
  I (tau @^-1` B r) (fun x => a (F0 x) (D (tau @^-1` B r) phi x)) v /\
  I (tau @^-1` B r) (fun x => dotY (g0f x) (phi x)) v) in hW0.
rewrite heP in hW0.
have hAp := @giusti_10_35_dilated_dirichlet_approximation R n k r hr (B r) hP
  u F theta a_j b_j ht ha hb' hLa hLb.
move: hAp; cbv zeta.
rewrite heP=> -[ht0 [ha0 [hb0 [hla hlb]]]].
have [W [hW [h [hh /andP[hh0 hhB]]]]] := @hHess u0 g0f F0 theta0 p0 b0 g1
  (fun j => ((r^-1)^+2 * s) * a_j j) (fun j => s * b_j j)
  hU0.1 hU0.2 hF0.1 hF0.2 hG0.1 hG0.2 hW0 ht0 ha0 hb0 hla hlb.
have hr0 := gt_eqF hr.
have hri : 0 < r^-1 by rewrite invr_gt0.
have hs0 : 0 <= s by rewrite /s invr_ge0 exprn_ge0 ?ltW.
have eR : r^-1*r = 1 by rewrite mulVf ?gt_eqF.
have eR2 : (r^-1)^+2 * r^+2 = 1 by rewrite -exprMn eR ?expr1n.
have eA : (r^-1)^+2 * (s * (r^+2 * b)) = b0.
  have e0 : (r^-1)^+2*(s*(r^+2*b)) = ((r^-1)^+2*r^+2)*(s*b) by ring.
  by rewrite e0 eR2 mul1r.
have hp0 : p0 <= b0.
  rewrite -eA.
  exact: (@ler_wpM2l R _ (sqr_ge0 _) _ _ (@ler_wpM2l R _ hs0 _ _ hp)).
have eb : s * (C0 * r^+2 * g0) = C0 * g1 by rewrite /g1; ring.
have hb0' : b0 <= C0 * g1.
  by rewrite -eb; exact: (@ler_wpM2l R _ hs0 _ _ hb).
have hBound : h <= C * g1.
  have e0 : C * g1 = K * ((C0 * g1+C0 * g1)+g1) by rewrite /C; ring.
  rewrite e0; apply: le_trans hhB (@ler_wpM2l R _ hK _ _ _).
  exact: lerD (lerD (le_trans hp0 hb0') hb0') (lexx _).
have hInvMap : inv @` (B r) = B 1.
  have h0 := @giusti_10_35_ball_homothety_image R m r^-1 r hri.
  rewrite (mulVf (lt0r_neq0 hr)) in h0.
  exact h0.
have heInv : inv @^-1` (B 1) = B r.
  have h0 := @giusti_10_35_ball_homothety_preimage R m r^-1 r hri.
  rewrite (mulVf (lt0r_neq0 hr)) in h0.
  exact h0.
have hCancel : cancel inv tau by move=> x; rewrite /inv /tau scalerA (mulfV (lt0r_neq0 hr)) scale1r.
have [hMass [hRM eMass]] := @giusti_10_35_ball_restricted_measure R m (0:E) r hr.
have [_ [h1M _]] := @giusti_10_35_ball_restricted_measure R m (0:E) 1 ltr01.
pose V i l j x := r^-1 * W i l j (inv x).
pose A2 := (r^-1)^+2 * r^+m.
exists V,(A2 * h); split.
- move=> i l j.
  have hFij := @giusti_10_26_gradient_coordinate_ltwo R m k E (mu (B 1)) (hm (B 1)) F0 b0 hF0.1 hF0.2 l j.
  have [hW0L hWd] := hW i l j.
  have [hSq _] := @giusti_10_3_scalar_lp_quadratic_moment R E (mu (B 1)) (hm (B 1)) (W i l j) hW0L.
  have [hVl [_ hVD]] := @giusti_10_35_dilated_weak_derivative R n r^-1 hri (B r) (B 1)
    (hB r) hU hInvMap hRM h1M _ (ltW hMass) eMass i
    (fun x => F0 x (e l) j) (W i l j) _ hFij hW0L hSq hWd.
  split.
  + exact: (@total_scalar_lp_scale R E (mu (B r)) (hm (B r)) (2:R)%:E r^-1 _ hVl).
  have e0 : (fun x => F0 (inv x) (e l) j) = fun x => F x (e l) j.
    by apply: funext=> x; rewrite /F0 hCancel.
  by rewrite e0 in hVD.
split.
- have hCh := @giusti_10_35_dilated_signed_integral R n r^-1 hri (B 1) _ _ hh.
  change (I (inv @^-1` B 1) (fun x => Wsq W (inv x)) (((r^-1)^+m)^-1 * h)) in hCh.
  rewrite heInv exprVn invrK in hCh.
  have hQ := @real_total_integral_scale R E (mu (B r)) (hm (B r)) _ _ ((r^-1)^+2) hCh.
  rewrite mulrA -/A2 in hQ.
  suff e0 : (fun x => Wsq V x) = fun x => (r^-1)^+2 * (Wsq W (inv x))
    by rewrite e0.
  apply: funext=> x; rewrite !mulr_sumr.
  apply: eq_bigr=> i _; rewrite mulr_sumr; apply: eq_bigr=> l _.
  rewrite mulr_sumr; by apply: eq_bigr=> j _; rewrite /V exprMn.
have hA2 : 0 <= A2 := mulr_ge0 (sqr_ge0 _) (exprn_ge0 _ (ltW hr)).
apply/andP; split; first exact: mulr_ge0 hA2 hh0.
apply: le_trans (@ler_wpM2l R A2 hA2 _ _ hBound) _.
have e0 : A2 * (C * g1) = C * ((r^-1)^+2 * r^+2) * ((r^+m * s) * g0) by rewrite /A2 /g1; ring.
have hrm : r^+m != 0 := lt0r_neq0 (exprn_gt0 m hr).
by rewrite e0 eR2 mulr1 /s (mulfV hrm) mul1r.
Qed.
End InteriorBallHessianScaling.
