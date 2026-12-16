(** MK2, Theorem 3.12. Exclude the tangent unit ball on the
    full curvature scale by recentering at the last maximum. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealMetricBackground RealNormUP
  NormDifferentialUP NormHigherCurveDerivativeUP NormDifferentialConvexBound NormedPrimitiveCell
  RelativeClassUP PartialFunctionUP PartialFunctionExtensionSealed LipschitzUP LipschitzBasic
  RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed.
From MK2 Require Import PositiveCosineZero BendingCurves DerivativeOnSubsets CompactCurveExtension
  BendingHalfScale BendingTangentBall.
From MK2 Require Import BendingMaximisingParameter BendingRecenteredPositions.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BendingFullScale.
Variables (R : realType) (n : nat).
Local Notation X := R^o.
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NX := (fun x : X => `|x|).
Local Notation hNX := (scalar_absolute_value_norm R).
Local Notation RM := (real_line_metric R).
Local Notation EM := (inner_metric_space hP).
Local Notation D := (@mk2_interval_curve_derivative R n).
Local Notation pi := (@mk2_pi R).
Local Notation Lip := (@is_metric_lipschitz R [the metricType R of RM] [the metricType R of EM]).

(** Source for [mk2_3_12_bending_curves]: Theorem 3.12 for the class
    two interval curve and the actual derivatives of Definition 3.4.
    The last maximum separates the cases of unit distance and
    strict separation used in the printed proof. *)
Theorem mk2_3_12_bending_curves (a b : R) (f : X -> E) :
  a < b -> (`[a,b] : set X) 0 ->
  @norm_class_relative R X E NX N hNX hN `[a,b] `[a,b] f 2%N -> f 0=0 ->
  (forall z, (`[a,b] : set X) z -> N (D a b f z)= 1 /\ N (D a b (D a b f) z)<= 1) ->
  forall r, (`[a,b] : set X) r -> 0 <= r -> r <= pi ->
  forall v : EM, N v= 1 -> B (D a b f 0) v=0 -> ~ ball v 1 (f r).
Proof.
move=> hab h0 hRel hF0 hBounds r hr hr0 hrPi v hv hOrth hInsideBall.
pose q := pi/2.
have hPiPos : 0 < pi by rewrite mk2_piE; exact: real_trigonometry_pi_positive (circular_trig_basic (@CircularTrigonometry.laws R)).
have hQPos : 0 < q by rewrite /q divr_gt0 // ltr0n.
have hTooClose : N (f r-v) < 1.
  have hDnear : mdist (f r : EM) v < 1.
    rewrite metric_sym; by move: hInsideBall; rewrite ballEmdist.
  exact hDnear.
have /andP [ha0 _] : a <= 0 <= b := h0.
have /andP [_ hrb] : a <= r <= b := hr.
have hI (z : X) : 0 <= z <= r -> (`[a,b] : set X) z.
  move=> /andP [hz0 hzr]; change (a <= z <= b).
  by rewrite (le_trans ha0 hz0) (le_trans hzr hrb).
have hInitial z : 0 <= z <= r -> z<=q -> 1 <= N (f z-v).
  move=> hz hzq; have /andP [hz0 _] := hz.
  exact: (@mk2_3_11_bending_half_scale R n a b f v hab h0 hRel hF0
    (fun x hx _ _ => hBounds x hx) hv hOrth z (hI z hz) hz0 hzq).1.
have hQR : q < r.
  case: (ltP q r)=> // hRQ.
  have hR : 0 <= r <= r by rewrite hr0 lexx.
  have hBad := le_lt_trans (hInitial r hR hRQ) hTooClose.
  by rewrite ltxx in hBad.
have [U [F [V [W [hIU [_ [hFields [hD [_ _]]]]]]]]] :=
  @mk2_compact_relative_class_two_fields R E N hN a b f hab hRel.
have hV z (hz : (`[a,b] : set X) z) : D a b f z=V z :=
  @PartialFunctionExtension.laws X E (@mk2_derivative_on_subset R E N hN `[a,b] f) 0
    z (V z) (hFields z hz).2.1.
have hDerivativeBound z : 0 <= z <= r -> exists L : Hom X E,
    has_norm_differential NX N U F z L /\ (forall w, N (L w) <= 1 * NX w).
  move=> hz; exists (scalar_coefficient_linear_map (V z)); split.
  - exact: (hD z (hIU z (hI z hz))).1.
  - move=> w; change (N (w*:V z) <= 1 * `|w|).
    by rewrite inner_normZ -(hV z (hI z hz)) (hBounds z (hI z hz)).1 mulr1 mul1r.
have hLip : Lip `[0,r] f.
  apply: metric_lipschitz_of_bound.
  split; first exact ler01.
  move=> x y hx hy; rewrite inner_metric_distanceE real_line_metric_distanceE
    -(hFields x (hI x hx)).1 -(hFields y (hI y hy)).1.
  exact (@norm_differential_convex_bound R X E NX N hNX hN U
    (fun z : X => 0 <= z <= r) F 1 (@scalar_closed_interval_inner_convex R 0 r) ler01 hDerivativeBound x y hx hy).
have [s [hs [hMaximum hLast]]] := @mk2_bending_last_distance_maximum R n f v r hr0 hLip.
have hN0 : N (f 0-v)= 1 by rewrite hF0 sub0r inner_normN hv.
have hOrigin : 0 <= (0:R) <= r by rewrite lexx hr0.
have hSge1 : 1 <= N (f s-v) by rewrite -hN0; exact: hMaximum 0 hOrigin.
have hSltR : s < r.
  have /andP [_ hsr] := hs; rewrite lt_neqAle hsr andbT; apply/eqP=> he.
  by move: hSge1; rewrite he (lt_geF hTooClose).
have hSgeQ (hEq : N (f s-v)= 1) : q<=s.
  have hQ : 0 <= q <= r by rewrite (ltW hQPos) (ltW hQR).
  have hLow := hInitial q hQ (lexx q).
  have hHigh := hMaximum q hQ.
  apply: (hLast q hQ); apply/eqP.
  by rewrite eq_le hHigh hEq hLow.
have hSPos : 0 < s.
  case: (eqVneq (N (f s-v)) 1)=> hS1; first exact: lt_le_trans hQPos (hSgeQ hS1).
  have /andP [hs0 _] := hs; rewrite lt_neqAle hs0 andbT; apply/eqP=> he.
  by rewrite -he hN0 eqxx in hS1.
pose u := D a b f s.
pose centre : E := v-f s.
have hU : N u= 1 := (hBounds s (hI s hs)).1.
have hCentre : N centre=N (f s-v) := real_seminorm_subtract hN.1 v (f s).
have hCentreGe1 : 1 <= N centre by rewrite hCentre.
have hNormal : B u centre=0.
  have hMaxF z (hz : 0 <= z <= r) : N (F z-v) <= N (F s-v).
    by rewrite (hFields z (hI z hz)).1 (hFields s (hI s hs)).1; exact: hMaximum z hz.
  have h := @mk2_bending_interior_maximum_orthogonal R n U F v (V s) s r
    hSPos hSltR hMaxF (hD s (hIU s (hI s hs))).1.
  by rewrite /u /centre (hV s (hI s hs)) -(hFields s (hI s hs)).1.
have hRecenter z : 0 <= z <= r -> `|z-s|<=q ->
    1 <= N (f z-v) /\ (1 < N centre -> 1 < N (f z-v)).
  move=> hz hq.
  have hR := @mk2_bending_positions_about_parameter R n a b s z f
    hab hRel hBounds (hI s hs) (hI z hz) hq.
  have [_ [_ [hWeak hStrict]]] := @mk2_3_10_tangent_ball_distances R n u centre (f z-f s) `|z-s|
    hU hNormal hCentreGe1 (normr_ge0 _) hq hR.
  have hShift : f z-f s-centre=f z-v by rewrite /centre opprB addrA subrK.
  rewrite hShift in hWeak hStrict.
  by split; first exact hWeak; move=> hc; exact: (hStrict hc).2.
have hGap : q < r-s.
  case: (ltP q (r-s))=> // hGap.
  have hR : 0 <= r <= r by rewrite hr0 lexx.
  have hAbs : `|r-s| <= q by rewrite ger0_norm // subr_ge0 ltW.
  have hBad := le_lt_trans (hRecenter r hR hAbs).1 hTooClose.
  by rewrite ltxx in hBad.
have hQuarterBefore : q <= s.
  case: (eqVneq (N (f s-v)) 1)=> hS1; first exact: hSgeQ hS1.
  have hStrict : 1 < N centre by rewrite hCentre lt_neqAle eq_sym hS1 hSge1.
  case: (ltP q s)=> [hq|hsq]; first exact: ltW hq.
  have hZero : `|(0:R)-s| <= q by rewrite sub0r normrN (ger0_norm (ltW hSPos)).
  have hBad := (hRecenter 0 hOrigin hZero).2 hStrict.
  by rewrite hN0 ltxx in hBad.
clear - hrPi hGap hQuarterBefore; rewrite /q in hGap hQuarterBefore; lra.
Qed.
End BendingFullScale.
