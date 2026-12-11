(** Federer (1969), 4.5.6, p. 479. Once the planar weak boundary
    fixes the characteristic limit locally, every sequence of
    blow-up factors has the same local phase limit. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness EuclideanAdditiveGroup EuclideanLebesgueDimensions
  EuclideanCharacteristicCurrent EuclideanCharacteristicRestriction
  CurrentSpaces CurrentBoundary CurrentSupportGeometry
  CurrentEvaluation CurrentAmbientVariation CurrentTranslations CurrentDilation
  CurrentMassSealed NormalCurrentsUP CurrentWeakSequenceLimit SmoothCompactSet
  MetricDensities MeasureUP MeasureAlmostUP BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityLocalReplacement GaussGreenCharacteristicBlowup
  GaussGreenBlowupCompactness GaussGreenCharacteristicBallCut
  GaussGreenBallCutWeakLimit
  GaussGreenCharacteristicCompactness GaussGreenPhaseErrorComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenBlowupPhaseLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := (j.+1).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n F hF k).
Local Notation Bd := (@current_boundary R h2 n j F hF).
Local Notation ambient T hT := (@current_ambient_variation R h2 n j T hT).
Local Notation spt T := (@current_support R h2 n F hF j T).
Local Notation val T phi := (@current_value R h2 n F hF j T phi).
Local Notation M T := (@CurrentMass.value R h2 n n F hF T).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation char A hA := (@euclidean_characteristic_current R h2 n A hA).
Variable (A : set X) (hA : measure_measurable Leb A).
Hypothesis hT : @is_locally_normal_current R h2 n F hF n (char A hA).
Variable (a : X) (s : R).
Hypothesis hs : 0 < s.
Local Notation B t := ([set x : XT | (@ball_distance R n 0 x <= (t)%R)%R]).
Local Notation W := ([set x : XT | @ball_distance R n 0 x < s]).
Local Notation K := (@closed_ball_index R n 0 s).
Local Notation tau := (@euclidean_translation R n (-a)).
Local Notation dil r := (@current_dilation_map R n r).
Local Notation P r := (dil r @` (tau @` A)).
Local Notation hP r hr :=
  (@gauss_green_characteristic_blowup_measurable R j a r hr A hA).
Local Notation Cut r := (P r `&` B s).
Local Notation hCut r hr :=
  (@gauss_green_characteristic_ball_cut_measurable R j 0 s (P r) (hP r hr)).
Local Notation sd U V := ((U `\` V) `|` (V `\` U)).

(** Source for [gauss_green_blowup_phase_limit_of_boundary]: the
    sequential compactness step in 4.5.6, p. 479. A sequence
    violating the asserted phase convergence would yield a
    characteristic limit with a different phase on the inner ball. *)
Theorem gauss_green_blowup_phase_limit_of_boundary (N : set X) (L : C j) :
  (@upper_metric_density R XT j (ambient (Bd (char A hA)) hT.2) a < +oo)%E ->
  (forall phi e, 0 < e -> exists q : R, forall r (hr : 0 < r), q < r ->
    `|val (Bd (char (P r) (hP r hr))) phi - val L phi| < e) ->
  (forall G (hG : measure_measurable Leb G),
    spt (Bd (char G hG) - L) `<=` ~` W ->
    measure_almost_everywhere_on Leb W [set x : X | G x <-> N x]) ->
  forall e : R, 0 < e -> exists q : R, 0 < q /\ forall r : R, q < r ->
    (Leb (sd (P r) N `&` B (s/2)) < e%:E)%E.
Proof.
move=> hDensity hWeak hClass e he.
have [d [hd hCompact]] := @gauss_green_blowup_characteristic_compactness R h2 j
  A hA hT a s hs hDensity.
apply: contrapT=> hNo.
have hPick i : exists r : R,
    d + i%:R < r /\ (e%:E <= Leb (sd (P r) N `&` B (s/2)))%E.
  apply: contrapT=> hNone; apply: hNo.
  have hi : 0 <= (i%:R : R) := ler0n R i.
  exists (d + i%:R); split; first by lra.
  move=> r hr; rewrite ltNge; apply/negP=> hBad.
  by apply: hNone; exists r.
have [r hr] := choice hPick.
have hdR i : d < r i.
  apply: le_lt_trans _ (hr i).1; by rewrite lerDl.
have hr0 i : 0 < r i := lt_trans hd (hdR i).
have [k [G [hG [hk hGK hConv]]]] := hCompact r hr0 hdR.
pose Pn i := char (P (r (k i))) (hP (r (k i)) (hr0 (k i))).
pose hPn i := @euclidean_characteristic_current_representable R h2 n
  (P (r (k i))) (hP (r (k i)) (hr0 (k i))).
have hBWeak :
    @is_current_weak_sequence_limit R h2 n j F hF (fun i => Bd (Pn i)) L.
  move=> phi eps hE; have [q hQ] := hWeak phi eps hE.
  pose l := Num.bound (Num.max q 0).
  have hQMax : q <= Num.max q 0 by rewrite le_max lexx.
  have h0Max : 0 <= Num.max q 0 by rewrite le_max lexx orbT.
  have hl : q < l%:R.
    exact: le_lt_trans hQMax (archi_boundP h0Max).
  exists l=> i hi.
  apply: hQ.
  apply: lt_trans hl _.
  apply: le_lt_trans _ (hr (k i)).1.
  have hki : (l%:R : R) <= (k i)%:R by rewrite ler_nat (leq_trans hi (hk i)).
  apply: le_trans hki _; by rewrite lerDr ltW.
have hBDiff : spt (Bd (char G hG) - L) `<=` ~` W.
  apply: (@gauss_green_ball_cut_weak_limit_boundary R h2 n j 0 s Pn hPn
    (char G hG) L _ hBWeak).
  move=> eps hE; have [l hl] := hConv eps hE; exists l=> i hi.
  rewrite (@gauss_green_characteristic_ball_cut R h2 j 0 s _ _ (hPn i)).
  exact: hl i hi.
have hAgree := hClass G hG hBDiff.
have hs2 : s/2 < s.
  by rewrite ltr_pdivrMr ?ltr0n // -{1}[s]mulr1 (ltr_pM2l hs) ltr1n.
have hSmall : B (s/2) `<=` W by move=> x hx; exact: le_lt_trans hx hs2.
have [l hl] := hConv e he.
have hM := hl l (leqnn l).
have hCutK : Cut (r (k l)) `<=` smooth_compact_carrier K.
  by move=> x hx; exact hx.2.
rewrite (@gauss_green_characteristic_mass_distance R h2 n K (Cut (r (k l))) G
  (hCut (r (k l)) (hr0 (k l))) hG hCutK hGK) in hM.
have hCmp := @gauss_green_phase_error_comparison R X Leb (Cut (r (k l))) G N W
  (B (s/2)) hm hSmall hAgree.
have eSet : sd (P (r (k l))) N `&` B (s/2) = sd (Cut (r (k l))) N `&` B (s/2).
  apply/seteqP; split=> x [hx hB].
  - split; last exact hB.
    have hBS : B s x := ltW (hSmall x hB).
    case: hx=> [[hx hn]|[hx hn]].
    + exact: (or_introl (conj (conj hx hBS) hn)).
    right; split; first exact hx.
    by move=> [hP' _]; exact: hn hP'.
  split; last exact hB.
  case: hx=> [[[hx _] hn]|[hx hn]].
  - by left; split.
  right; split; first exact hx.
  by move=> hP'; apply: hn; split; [exact hP'|exact: ltW (hSmall x hB)].
have hGood := le_lt_trans hCmp hM.
by move: (hr (k l)).2; rewrite eSet leNgt hGood.
Qed.
End GaussGreenBlowupPhaseLimit.
