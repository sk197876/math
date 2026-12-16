(** Menne (2013), first reduction in Theorem 3.4, p. 723.
    Take a classical Sobolev approximant on an intermediate ball.
    The scalar derivatives are bounded on the closed inner ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanBallVolume EuclideanStiefelInnerSplitting FiniteCoordinates Hom InnerNorm InnerMetric
  InnerNormedTopology NormMetric RealNormUP HilbertFormCompactness NormDifferentialUP NormClassOneUP
  NormCompactFunctionBound FiniteNormBoundedCompact MetricClosedBalls
  NormClassOneRestriction SphereIntegralParametric
  MeasureUP MeasureRestriction MeasureIntegralUP TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice
  TotalScalarLpFiniteSeminorm SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative SobolevClassicalDerivative SobolevTraceGradientApproximation
  SobolevGradientLength SobolevClassicalGradient PotentialMorreyMollification SobolevLocalIntegrability.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction BoundaryCoordinateSquareMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorScalarApproximation.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation e := (@coordinate_basis R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable a : T.
Local Notation B r := [set x : T | NX (x-a) < r].
Local Notation hB r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu r := (measure_restrict Leb (B r)).
Local Notation hm r := (measure_restrict_is_measure hLeb (B r)).
Local Notation L r := (total_scalar_lp (mu r) (2:R)%:E).
Local Notation N r := (finite_total_scalar_lp_norm (mu r) (2:R)%:E).
Local Notation G P x := (@gt_classical_gradient R m P x).

Local Lemma scalar_gradient_entry_compact_bound (v : X -> R^o) (P : X -> Hom X R^o) s t i :
  0 < s -> s < t -> is_norm_class_one_field NX NS (B t) v P ->
  exists M, 0 < M /\ forall x, B s x -> `|P x (e i)| <= M.
Proof.
move=> hs hst hP.
pose K := @metric_closed_ball R XT a s.
have hK : compact K :=
  @finite_norm_metric_boundedly_compact R X NX GX m e (@coordinate_basisP R m) a s (ltW hs).
have hKM x : K x -> NX (x-a) <= s.
  move=> hx; move: hx; by rewrite /K /metric_closed_ball /= real_norm_metric_distanceE -opprB inner_normN.
have hBK x : B s x -> K x.
  move=> hx; by rewrite /K /metric_closed_ball /= real_norm_metric_distanceE -opprB inner_normN; exact: ltW hx.
have hKT : K `<=` B t by move=> x hx; exact: le_lt_trans (hKM x hx) hst.
have hC : norm_class_zero NX NS (B t) (fun x => P x (e i)).
  move=> x hx; split; first exact: (@gt_ball_norm_domain_interior R m a t x hx).
  move=> d hd.
  have [q [hq hQ]] := (@norm_class_one_continuity R X R^o NX NS (B t) v P hP x hx) (d/2)
    (divr_gt0 hd (ltr0n R 2)).
  exists q; split; first exact hq.
  move=> h hDom hSmall.
  have h0 := hQ h hDom hSmall (e i).
  have eD : (P (x+h)-P x) (e i) = P (x+h) (e i)-P x (e i).
    by rewrite -[-P x]scaleN1r hom_addE hom_scaleE scaleN1r.
  rewrite eD coordinate_basis_inner_norm mulr1 in h0.
  apply: le_lt_trans h0 _.
  by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have [M [hM hBnd]] := @norm_class_zero_compact_bounded R X R^o NX NS GX GS
  (B t) K _ hK hKT hC.
by exists M; split; [exact hM|move=> x hx; exact: hBnd x (hBK x hx)].
Qed.

Theorem menne_3_4_scalar_interior_classical_approximation (s r tol : R) (u : X -> R) (F : 'I_m -> X -> R) :
  (0 < m)%N -> 0 < s -> s < r -> 0 < tol -> L r u ->
  (forall i, L r (F i) /\ has_weak_derivative (hB r) (gt_one_coordinate_multiindex i) u (F i)) ->
  exists (v : X -> R) (P : X -> Hom X R^o),
    is_norm_class_one_field NX NS (B s) v P /\
    L s v /\ (forall i, L s (fun x => P x (e i)) /\
      has_weak_derivative (hB s) (gt_one_coordinate_multiindex i) v (fun x => P x (e i))) /\
    (forall i, exists M, 0 < M /\ forall x, B s x -> `|P x (e i)| <= M) /\
    L s (fun x => v x-u x) /\ N s (fun x => v x-u x) < tol /\
    L s (fun x => NX (G P x - [ffun i => F i x])) /\
    N s (fun x => NX (G P x - [ffun i => F i x])) < tol.
Proof.
move=> hm0 hs hsr hTol hu hWeak.
pose t := (s+r)/2.
have ht : 0 < t by rewrite /t; lra.
have hst : s < t by rewrite /t; lra.
have htr : t < r by rewrite /t; lra.
have hTwo : (1:R) < 2 := ltr1n R 2.
have hTwo1 := ltW hTwo.
have [v [P [hV [hVp [hGp hLimit]]]]] :=
  @gt_7_26_interior_ball_classical_approximants R m a 2 t r u F hm0 hTwo htr hu hWeak.
have [j hJ] := hLimit tol hTol.
have [hJV hJG] := hJ j (leqnn j).
have hPO : is_norm_class_one_field NX NS (B ((t+r)/2)) (v j) (P j) := hV j.
have hMid : t < (t+r)/2 by lra.
have hPC : is_norm_class_one_field NX NS (B t) (v j) (P j).
  apply: (@norm_class_one_field_open_restriction R X R^o NX NS (B ((t+r)/2)) (B t) (v j) (P j)).
  - by move=> x hx; exact: lt_trans hx hMid.
  - exact: (@gt_ball_norm_domain_interior R m a t).
  exact hPO.
have hGP i : L t (fun x => P j x (e i)).
  have eG : (fun x => G (P j) x i) = (fun x => P j x (e i)).
    by apply: funext=> x; rewrite /gt_classical_gradient ffunE.
  by rewrite -eG; exact: hGp.
have hSub : B s `<=` B t by move=> x hx; exact: lt_trans hx hst.
pose mass := @euclidean_unit_ball_volume R m*t^+m.
have hMass0 : 0 <= mass := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW ht)).
have hMass : mu t setT=mass%:E.
  rewrite /measure_restrict setIT.
  have eb : B t = [set x : T | `|x-a| < t] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite eb euclidean_ball_measure.
have hLocal f : L t f -> @locally_integrable R m (B t) f.
  exact: (@gt_7_22_lp_locally_integrable R m (B t) 2 mass f hTwo hMass0 hMass).
have hD i := @gt_7_22_classical_first_weak_derivative R m (B t) (hB t) (v j) (P j)
  i hPC (hLocal _ (hVp j)) (hLocal _ (hGP i)).
have hLRes f := @gt_ball_lp_restriction R m a 2 s t f hTwo1 (ltW hst).
have hVres := (hLRes _ (hVp j)).1.
have hPres i := (hLRes _ (hGP i)).1.
have hErrVal := @total_scalar_lp_subtract R T (mu t) (hm t) (2:R)%:E _ _
  (hVp j) (@gt_ball_lp_restriction R m a 2 t r u hTwo1 (ltW htr) hu).1.
have hErrGrad i : L t (fun x => (G (P j) x - [ffun i0 => F i0 x] : X) i).
  have eG : (fun x => (G (P j) x - [ffun i0 => F i0 x] : X) i) =
      (fun x => G (P j) x i-F i x) by apply: funext=> x; rewrite !ffunE.
  rewrite eG; apply: (@total_scalar_lp_subtract R T (mu t) (hm t)).
  - exact: hGp.
  exact: (@gt_ball_lp_restriction R m a 2 t r (F i) hTwo1 (ltW htr) (hWeak i).1).1.
have hErr := @gt_sobolev_gradient_length_lp R T m (mu t) (hm t) 2 hTwo1
  (fun x => G (P j) x - [ffun i => F i x]) hErrGrad.
have [hVS hVSB] := hLRes _ hErrVal.
have [hGS hGSB] := hLRes _ hErr.
exists (v j),(P j); split.
- exact: (@norm_class_one_field_open_restriction R X R^o NX NS (B t) (B s) (v j) (P j) hSub (hB s) hPC).
split; first exact hVres.
split.
- move=> i; split; first exact: hPres.
  exact: (@giusti_10_3_weak_derivative_restrict R m (B s) (B t) (hB s) (hB t)
    hSub 1%N (gt_one_coordinate_multiindex i) _ _ (hD i)).
split.
- move=> i; exact: (@scalar_gradient_entry_compact_bound (v j) (P j) s ((t+r)/2) i hs (lt_trans hst hMid) hPO).
by split; [exact hVS|split; [exact: le_lt_trans hVSB hJV|split; [exact hGS|exact: le_lt_trans hGSB hJG]]].
Qed.
Theorem menne_3_4_scalar_interior_approximation (s r tol : R) (u : X -> R) (F : 'I_m -> X -> R) :
  (0 < m)%N -> 0 < s -> s < r -> 0 < tol -> L r u ->
  (forall i, L r (F i) /\ has_weak_derivative (hB r) (gt_one_coordinate_multiindex i) u (F i)) ->
  exists (v : X -> R) (P : X -> Hom X R^o),
    L s v /\ (forall i, L s (fun x => P x (e i)) /\
      has_weak_derivative (hB s) (gt_one_coordinate_multiindex i) v (fun x => P x (e i))) /\
    (forall i, exists M, 0 < M /\ forall x, B s x -> `|P x (e i)| <= M) /\
    L s (fun x => v x-u x) /\ N s (fun x => v x-u x) < tol /\
    L s (fun x => NX (G P x - [ffun i => F i x])) /\
    N s (fun x => NX (G P x - [ffun i => F i x])) < tol.
Proof.
move=> hm0 hs hsr hTol hu hWeak.
have [v [P h]] := @menne_3_4_scalar_interior_classical_approximation s r tol u F hm0 hs hsr hTol hu hWeak.
by exists v,P; exact h.2.
Qed.
End InteriorScalarApproximation.
