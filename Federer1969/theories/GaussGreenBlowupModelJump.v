(** Federer (1969), 4.5.6, pp. 478–479. At a positive weak
    tangent that agrees locally with a halfspace boundary, the
    two possible characteristic phase values force multiplicity
    one. Local compactness supplies a limit for the comparison. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness EuclideanAdditiveGroup EuclideanLebesgueDimensions
  EuclideanCharacteristicCurrent EuclideanCharacteristicRestriction
  CurrentSpaces CurrentBoundary CurrentEvaluation
  CurrentSupportLinearUnion CurrentAmbientVariation CurrentTranslations
  CurrentDilation NormalCurrentsUP CurrentWeakSequenceLimit
  SmoothCompactSet MetricDensities
  MeasureUP MeasureAlmostUP BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityLocalReplacement GaussGreenCharacteristicBlowup
  GaussGreenBlowupCompactness GaussGreenCharacteristicBallCut
  GaussGreenBallCutWeakLimit
  GaussGreenCharacteristicJumpAction GaussGreenBlowupPhaseLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenBlowupModelJump.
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
Local Notation bd := (@current_boundary R h2 n j F hF).
Local Notation amb T hT := (@current_ambient_variation R h2 n j T hT).
Local Notation spt T := (@current_support R h2 n F hF j T).
Local Notation act T phi := (@current_value R h2 n F hF j T phi).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation char A hA := (@euclidean_characteristic_current R h2 n A hA).
Variable (A : set X) (hA : measure_measurable Leb A).
Hypothesis hT : @is_locally_normal_current R h2 n F hF n (char A hA).
Variable (a : X) (s : R).
Hypothesis hs : 0 < s.
Local Notation B t := ([set x : XT | (@ball_distance R n 0 x <= (t)%R)%R]).
Local Notation W := ([set x : XT | @ball_distance R n 0 x < s]).
Local Notation tau := (@euclidean_translation R n (-a)).
Local Notation dil r := (@current_dilation_map R n r).
Local Notation P r := (dil r @` (tau @` A)).
Local Notation hP r hr :=
  (@gauss_green_characteristic_blowup_measurable R j a r hr A hA).
Local Notation S r hr := (char (P r) (hP r hr)).
Local Notation sd U V := ((U `\` V) `|` (V `\` U)).

Variable L : C j.
Hypothesis hDensity :
  (@upper_metric_density R XT j (amb (bd (char A hA)) hT.2) a < +oo)%E.
Hypothesis hWeak : forall phi e, 0 < e -> exists q : R, forall r (hr : 0 < r),
  q < r -> `|act (bd (S r hr)) phi - act L phi| < e.

(** Source for [gauss_green_blowup_characteristic_germ_exists]:
    a subsequential characteristic limit whose boundary agrees
    with the actual weak tangent on the testing ball, as used in
    4.5.6, p. 479. *)
Local Lemma gauss_green_blowup_characteristic_germ_exists :
  exists (G : set X) (hG : measure_measurable Leb G),
    spt (bd (char G hG) - L) `<=` ~` W.
Proof.
have [d [hd hCompact]] := @gauss_green_blowup_characteristic_compactness R h2 j
  A hA hT a s hs hDensity.
pose r (i : nat) := d + i.+1%:R.
have hLarge i : d < r i by rewrite /r ltrDl ltr0n.
have hr0 i : 0 < r i := lt_trans hd (hLarge i).
have [k [G [hG [hk hGK hC]]]] := hCompact r hr0 hLarge.
pose Cn i := S (r (k i)) (hr0 (k i)).
pose hCn i := @euclidean_characteristic_current_representable R h2 n
  (P (r (k i))) (hP (r (k i)) (hr0 (k i))).
have hConverges :
    @is_current_weak_sequence_limit R h2 n j F hF (fun i => bd (Cn i)) L.
  move=> phi e he; have [q hQ] := @hWeak phi e he.
  pose l := Num.bound (Num.max q 0).
  have hQMax : q <= Num.max q 0 by rewrite le_max lexx.
  have h0Max : 0 <= Num.max q 0 by rewrite le_max lexx orbT.
  have hl : q < l%:R.
    exact: le_lt_trans hQMax (archi_boundP h0Max).
  exists l=> i hi.
  apply: hQ.
  have hki : (l%:R : R) <= (k i).+1%:R.
    by rewrite ler_nat (leq_trans hi (leq_trans (hk i) (leqnSn (k i)))).
  apply: lt_le_trans hl (le_trans hki _).
  by rewrite /r lerDr ltW.
exists G, hG.
apply: (@gauss_green_ball_cut_weak_limit_boundary R h2 n j 0 s Cn hCn
  (char G hG) L _ hConverges).
move=> e he; have [l hl] := hC e he.
exists l=> i hi.
rewrite (@gauss_green_characteristic_ball_cut R h2 j 0 s _ _ (hCn i)).
exact: hl i hi.
Qed.

(** Source for [gauss_green_blowup_model_unit_jump]: once the
    positive multiple of a characteristic halfspace boundary is
    identified on the fixed testing ball, its multiplier is one
    and the characteristic blow-ups converge in local volume. *)
Theorem gauss_green_blowup_model_unit_jump (N : set X)
    (hN : measure_measurable Leb N) (d : R) :
  0 < d -> open W -> connected W -> (0 < Leb (W `&` N))%E ->
  (0 < Leb (W `\` N))%E -> spt (L - d *: bd (char N hN)) `<=` ~` W ->
  d = 1 /\ forall e : R, 0 < e -> exists q : R, 0 < q /\ forall r : R,
    q < r -> (Leb (sd (P r) N `&` B (s/2)) < e%:E)%E.
Proof.
move=> hd hW hConnected hIn hOut hModel.
have hClass G (hG : measure_measurable Leb G) :
    spt (bd (char G hG) - L) `<=` ~` W ->
    d = 1 /\ measure_almost_everywhere_on Leb W [set x : X | G x <-> N x].
  move=> hGerm.
  apply: (@gauss_green_characteristic_boundary_jump R h2 j G N W hG hN d
    hW hConnected hIn hOut hd).
  rewrite linearB linearZ.
  have -> : bd (char G hG) - d *: bd (char N hN) =
      (bd (char G hG) - L) + (L - d *: bd (char N hN)).
    by rewrite addrA subrK.
  have hSpt := @current_support_linear_union R h2 n j F hF 1
    (bd (char G hG) - L) (L - d *: bd (char N hN)).
  rewrite scale1r in hSpt.
  by move=> x hx; case: (hSpt x hx); [exact: hGerm x|exact: hModel x].
have [G [hG hGerm]] := gauss_green_blowup_characteristic_germ_exists.
split; first exact (hClass G hG hGerm).1.
apply: (@gauss_green_blowup_phase_limit_of_boundary R h2 j A hA hT a s hs N L
  hDensity hWeak).
by move=> V hV hv; exact: (hClass V hV hv).2.
Qed.
End GaussGreenBlowupModelJump.
